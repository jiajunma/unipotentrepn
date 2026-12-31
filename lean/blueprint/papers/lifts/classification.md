# Exhaustion by the full labels at a good parameter

[Construction 2.4–6, 3.6, 3.16, 5.1–3](https://doi.org/10.1090/jams/1082) ·
[Packet count](../counting/paintings.md) · [Tower](tower.md) ·
[#697](https://github.com/jiajunma/unipotentrepn/issues/697) ·
[#698](https://github.com/jiajunma/unipotentrepn/issues/698) ·
[#700](https://github.com/jiajunma/unipotentrepn/issues/700)

## F0. Identifying the ambient spaces

Write $\epsilon$ for the symmetry of $B$ and $\eta=L^2$.
With $H(u,v)=B(Lu,Jv)$ linear in the first argument,
$L$ is unitary and $J$ antiunitary since they commute,
$L$ preserves $B$ and $J$ conjugates it. Recover
$B(u,v)=H(L^{-1}u,J^{-1}v)$. It suffices to put $L,J$
in a common orthonormal basis. There are three cases.

* For $\eta=1$, the two eigenspaces are orthogonal and
  $J$-stable. If $\epsilon=1$, use a real orthonormal
  basis of each fixed space. Indeed every vector is a
  real fixed vector plus $i$ times another, by the sum
  and difference with its conjugate, and $H$ is real
  there. The block of $B$ on each basis vector is its
  $L$ eigenvalue.
* For $\eta=1,\epsilon=-1$, choose a unit vector $u$
  at a time in each eigenspace. Then $v=Ju$ is orthogonal
  to $u$ by $J^2=-1$ and antiunitarity. Use the pair
  and continue on its $J$-stable perpendicular. On each
  pair $Jv=-u$ and $B(u,v)=-B(v,u)$ is the eigenvalue.
  Both eigenspace dimensions are even as required.
* For $\eta=-1$, the eigenspaces for $i,-i$ are orthogonal
  and exchanged by $J$. Take any orthonormal basis on
  the first side and its image on the second. Each pair
  $u,v=Ju$ satisfies $Jv=-\epsilon u$ and
  $B(u,v)=-i,\ B(v,u)=-\epsilon i$.

In the two paired cases the diagonal entries of $B$ vanish
and distinct blocks are orthogonal. Conversely these blocks
with antilinear $J$ give $J^2=\epsilon\eta$, conjugate the
form, commute with $L$ and give identity Gram matrix for
$H$, by the displayed entries. The prescribed multiplicities
give existence, with the empty sum allowed. Matching the
bases proves 4.1. In particular we can use a single standard
space for each ordered signature on both sides of every
comparison. Changes between two such identifications are
isometries commuting with $L,J$ and thus compact. On a
cover use any compact lift for the conjugation, independent
of the central sign. This keeps the two deck actions intact.

## F1. The two compact cosets

In positive orthogonal dimension put
$K=\mathrm O(p)\times\mathrm O(q)$ and
$K^+=\ker(\det:K\to\{\pm1\})$. Choose a reflection $c$
in any nonzero block. This works on either axis and $c^2=1$.
Transport of a special pair $T$ by $c$ means precomposing
both actions by conjugation and is denoted by $T^c$.
Use the same Lie algebra for both groups.

Restriction preserves finite generation and admissibility.
For the latter, copies of a fixed irreducible compact
$K^+$-type are tested by maps from its two-coset induction
to $K$. Indeed a map on the first copy extends on the
second by $c$, and restricting back is inverse. This finite
dimensional test contains only finitely many $K$-types.
Conversely finite multiplicities for $K^+$ imply them
for $K$ by restricting the type. For a simple full pair
$S$ choose a simple quotient $T$ of the restriction.
A maximal proper subpair exists since an increasing chain
of proper subpairs cannot cover a finite generating set.
Intersect the kernel with its $c$-translate. The intersection
is full invariant and proper and hence zero. Thus the two
quotients together embed the restriction in $T\oplus T^c$,
surjecting to each summand. If the first projection is
injective the restriction is simple. Otherwise its kernel
maps onto the second simple summand and the image is the
whole sum.

Let $\mathcal I(T)$ be that sum with $c$ interchanging the
copies. It carries the full pair relations since $c$ transports
both actions and the differential condition is unchanged.
If $T$ and $T^c$ are inequivalent, any special submodule
of the sum is zero, one of the two summands or the whole.
Indeed a submodule projecting onto both factors and having
zero intersections with each would be the graph of an
isomorphism. Interchange now gives full simplicity. The pair
$\mathcal I(T)$ is isomorphic to its determinant twist by
changing sign on the second summand.

If $T\simeq T^c$, a nonzero implementing operator has
scalar square. A commuting endomorphism is scalar since on
a nonzero finite compact isotypic space it has an eigenvalue
and the corresponding eigenspace in the pair is invariant.
Rescale the implementing operator to $J^2=1$. The two
extensions by $c\mapsto J,-J$ are simple and inequivalent
by the same scalar test and differ by determinant. The maps
$(v,w)\mapsto v\pm Jw$ give an isomorphism from
$\mathcal I(T)$ to their direct sum. Thus $S$, embedded
as above by $v\mapsto(f(v),f(cv))$ for the special quotient
$f$, is one of those two extensions. This also proves
exhaustion over every special class. For any stable ideal
acting by zero on $T$ it acts by zero on $T^c$ and the sum.
In particular when the special packet is closed under $c$
and is defined by this same ideal, each fixed class contributes
two full classes, and a two-element orbit contributes one.
The full count is at most twice the special count, with
equality precisely when every class is fixed. These conclusions
include the empty packet. At defining dimension zero the two
groups are identical and there is only the trivial pair.

## F2. The upper bound at a fixed ordered signature

Work before using the construction for exhaustion. In good
parity the empty bad factor in (31) has coefficient one. The
unselected shapes of I3 are exactly (3.7), with the same
alphabet and ordered signature. In particular both $B$ labels
are counted with their respective signature contributions.
The primitive pairs in (3.8) use the same parity of starting
index and the same positive even difference, including a
terminal even entry followed by zero. Thus U6 and U10 give
the size of the inner label set as the packet count of
Counting 2.27. In $C,M,C^*,D^*$ this is already the desired
group, with the same genuine condition in $M$. There is no
contribution from a forbidden quaternionic list.

In the orthogonal rows this gives the special group count.
For positive odd dimension an odd orthogonal element has
the same conjugation on the Lie algebra as its negative,
of determinant one. Hence the invariant central character
and greatest ideal are the same. In positive even dimension
with good parity there are at least two odd dual rows.
Each gives a zero in the neutral string, so at least one
Cartan coordinate is zero. By FC1 the full stable ideal over
the invariant character equals the greatest ideal over the
unique full character. In both cases the packet is therefore
defined on restriction and induction by the same stable
ideal. Apply F1. There are at most twice as many simple
full pairs as inner labels. This is (3.9) since the final
bit is free exactly here. In empty $D$ there is one label
and the group is trivial. This proves 3.6 independently of
any occurrence or injectivity of these lifts.

## F3. Testing isomorphism at the same dual orbit

Take two full labels for the same ordered form and good
dual list. By R3–R4 each defines a simple pair in the packet.
Isomorphism identifies the equivariant cycles because the
filtration may be transported by the isomorphism and the
cycle is filtration independent. Thus the marks compared
below include the actual action of every stabilizer component.

Induct on the number of positive dual rows, simultaneously
for all signatures. At an empty list the ordered signature
fixes the seed. For $B$ the two values of the last bit
give distinct characters on the one reflection. At other
empty seeds there is no last bit. In $C^*,D^*$ any painting
forces quasi-distinction by G7 and G9 recovers the whole
parameter from the signed term. At positive ordinary depth,
for $B,D$ recover $e$ and $\epsilon$ by 4.12. The smaller
balanced signature is fixed by its size. For $C,M$ recover
the ordered smaller signature and the input bit by 4.13.
Thus **both** groups and **both** twisting characters agree
at the present step, even when several consecutive pairs tie.

Cancel the common output signs. By R3 each polynomial lift
of the pre-twisted smaller pair has the same nonzero simple
quotient. These are the arrows in the Howe relation for the
same oscillator of Table 2.1. Identifying equal signatures
by a graded isometry preserves the alternating form, the
vacuum and the two compact actions, hence also the polynomial
quotient. The reverse projection of the relation (JH1)
identifies the pre-twisted simple inputs. Cancel the common
input sign. Both inputs are now smaller labels with final
bit zero, so induction identifies the smaller extended
painting. In $C,M$ G3 and the recovered first bit restore
the original selection and painting. In $B,D$ use 3.15(b)
with the common descent, signature and $\epsilon$, and the
unique inverse position shift. In particular a middle
primitive choice is retained. Conversely identical labels
give isomorphic pairs by the same recursion and the
isometry comparison. This proves the full isomorphism test.
It uses the geometric tests only up to the bits they recover.

## F4. The good classification and its cycles

The domain of (5.1) or (5.2) is finite because both the
painting and the selected subset concern finite diagrams
and each additional bit has at most two values. By F2 its
size bounds the packet from above and by F3 it injects into
that packet. Hence every simple pair in the packet is
obtained exactly once, proving 5.2 even when the label set
is empty. In both orthogonal types at positive dimension
the upper bound in F1 must be attained, so every special
class there is fixed by reflection and has exactly two
extensions interchanged by determinant. In particular the
restriction of any such full pair is simple.

The line on the seed, each normalized oscillator, the
closed differences and the twists of (3.16) are exactly
those of R1. Consequently 5.1 and 5.2 give both assertions
of 3.16. For the introduction, the defining group, the
half-neutral ideal, the independent subset and the
fixed-signature condition are the ones just used. Thus
the identity map on these labels and the same pair on the
representation side give 2.4, including the exceptional
zero-dimensional $D$ case. The invariant forms and
unitary completions are those of R4. If two such completions
are unitarily equivalent, their smooth compact-finite pairs
are isomorphic by differentiation. Conversely an isomorphism
of the pairs identifies the forms up to a positive scalar.
Indeed on each finite isotypic space use the first form to
represent the second by an operator. Their direct sum
commutes with the whole compact action and all Lie letters
by invariance, and hence is scalar by simplicity. Rescaling
gives a unitary intertwiner on the completions by uniqueness
of integration for positive pairs.

For every packet member choose the unique label of 5.2.
Its equivariant cycle is (4.22) with the final character
by 5.1, so 4.10 proves 5.3(a). At quasi-distinction the
map 4.11 has domain exactly the same full label set.
To invert the packet cycle map, take an admissible datum,
recover its full label by P5 and take the pair of 5.2.
Its cycle is the prescribed datum by 5.1. Conversely on a
packet member the same procedure returns its unique label,
hence the member itself. These are 5.3(b) and 2.6 with no
restriction on whether the prescribed set is empty. For
the starred types M1 has no orthogonal primitive bits, and
G9 with M5 realizes every signed orbit when the list has
no designated tie. With a tie the slice and packet are
both empty.
