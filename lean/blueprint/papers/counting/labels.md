# Reading the half-neutral left cell

[Counting v4, §§8.3–8.4](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=55) · [#775](https://github.com/jiajunma/unipotentrepn/issues/775) · [C02 and C05](../../../../papers/BMSZ_JEMS_correction.tex#L315) · [The D calculation](../../../../papers/BMSZ_counting_D.tex#L254)

We derive (8.6)–(8.12) on the actual integral Weyl group. We use
one increasing-box rule for both signed groups. It takes account of
the order of the sign twist in the definition of the cell. The
geometric comparison will use the maximal ideal at this same
parameter. Throughout, $M$ denotes $\widetilde C$.

## I1. The parabolic and its fixed lines

Write $B_n=W_n$ for the signed group and $D_n=W'_n$ for the even
subgroup. Use $E(L,R)$ with diagrams in ordinary row notation,
the first color trivial on coordinate signs. Thus $c_i(L)$ and
$c_i(R)$ are column heights. The subset model in
[B3](../joseph/signatures.md#b3-labels-for-the-two-signed-groups)
attaches to a subset $A$ of the second color the space
$S^L(A^c)\otimes S^R(A)$ with coordinate character the product
on $A$. Here $S^\lambda$ has shape $\lambda$ in rows.

By [N8](../casian/counts.md) the integral group is a product on
bad and good slots, in this order. At half a dual neutral element
a row $2a+1$ supplies positive levels $1,\ldots,a$ and a zero.
A row $2a$ supplies levels $1/2,\ldots,a-1/2$ in steps of one.
The levels count positive weights in the full standard space
before choosing one coordinate per opposite pair. Two zeros
give one zero coordinate, with one unpaired zero discarded in
odd orthogonal dimension. Thus on either block the stabilizer
at a nonnegative list is
$$
     \widehat P=B_k\times\prod_{j\ge1}\mathfrak S_{m_j},
     \qquad P=\widehat P\cap H,\quad H=B_n\ \text{or}\ D_n, \tag{26}
$$
where $k$ counts zero coordinates and $m_j$ counts rows with
$a\ge j$ in that block. Keep the conjugation used to change
negative entries, since it can exchange two $D_n$ types.
The stabilizer formula follows by permuting equal values and
changing signs only at zeros. Product decomposition holds also
in mixed even orthogonal type, since the integral group already
requires evenness separately. A positive level never mixes the
two residues. Use the trivial group at zero.

For the full group, $\dim E(L,R)^{\widehat P}$ counts chains
starting with the row of length $k$ on the left and the empty
right. At step $j$ add a horizontal strip to each diagram, of
total size $m_j$. Indeed first induce the trivial representation
of $\mathfrak S_m$ to $B_m$. Its sign-subgroup model is the
regular space of the coordinate signs with permutations acting
on them. Each sign weight occurs once, with trivial action of
its permutation stabilizer. These are just the two single-row
diagrams of all splits of $m$. Induce the blocks in stages.
For two signed blocks, after fixing a weight $A$ on their union,
the distributions of that weight among the blocks with the
prescribed sizes are permuted transitively by the permutations
of each color. On one distribution the stabilizer acts by the
two separate products of the Specht modules. Thus signed
induction is ordinary induction separately in each color.
The [strip calculation A1](../sommers/degrees.md#a1-branching-for-the-individual-labels)
gives the claimed rule by reciprocity.

In $D_n$ apply the rule first to the whole restriction. If
$k=0$ the subgroup in (26) is unchanged. If $k>0$ the fixed
dimension for $P$ is the sum of the chain counts for $(L,R)$
and $(R,L)$, by splitting the $P$-fixed space by the two
characters of $\widehat P/P$. The nontrivial character is
the restriction of the product of coordinate signs, which
exchanges the diagrams. By B3 a nondiagonal restriction is
simple, with just the two orders above it. On the nonempty
diagonal this calculation still counts both halves together.

## I2. Selecting the chains of the required order

In $H$ put $\theta=1$ for $B_n$ and $\theta=0$ for $D_n$.
Use $N>n$ and form the two decreasing lists
$$
         L_i=c_i(L)+N-i,\qquad
         R_i=c_i(R)+N+\theta-i                              \tag{27}
$$
of lengths $N,N+\theta$. In formulas involving slots these
letters always mean the entries, not the diagrams. The generic
order $a_{\rm L}$ of the **sign twist** of any type in the
restriction is the sum of pairwise minima of the union less
that of the empty pair. Indeed by [F2](../joseph/classical.md#f2-the-first-symmetric-degree-in-classical-type)
sign transposes the diagrams and exchanges them in $B_n$, and
transposes up to exchange in $D_n$. Apply [A4](../sommers/degrees.md#a4-the-order-as-a-sum-of-minima)
in decreasing order. This includes both halves when split.

At initialization raise the first $k$ left slots of the empty
pair by one. Their initial values are distinct. Counting for
each the number of strictly higher entries counts exactly the
unit gains in pairwise minima, since no equal pair is raised
on both sides. This gives
$\sum_{i=1}^k(2(i-1)+\theta)=k(k-1)+\theta k$.
At each following step raise $m_j$ distinct entries by one.
Every pair among them adds one to the sum of minima. The
only other gains are exactly one for each raised entry
strictly below an unraised one. Thus the increment is at
least $\binom{m_j}{2}$, with equality precisely when a set
of the $m_j$ largest entries is raised. This can always be
done, since within each color the chosen entries form a
prefix, which is a horizontal strip. Its result again has
strictly decreasing entries in each color.

The sum of these lower bounds is exactly the number of
positive roots of $P$, by (26), including $D_1$. It is
$a_{\rm L}(\operatorname{sgn}_P)$ by [Y3](../joseph/maximal.md#y3-truncation-at-the-parabolic-degree).
Hence by that section the types in the sign-twisted
$J$-induction are precisely those obtained by the largest-entry
rule, retaining actual fixed multiplicities. Orders add on
products, so one must attain the lower bound on each block.
This proves necessity as well as sufficiency for the entire
support of C-3.34.

Order the slots just after initialization. A strict inequality
persists at every later step, and a tie once broken never
returns. Thus in any retained chain we may order the initial
ties by the final values. Every subsequent step then raises
the first $m_j$ entries in this one order. Conversely any
order of initial ties works. The increase at position $h$
is $\#\{j:m_j\ge h\}$, exactly the $h$-th largest $a$ in
the original row list, padded by zeros. In particular every
ordered endpoint has a unique chain, since a tie still
present at the end was never cut. Swapping equal increments
does not distinguish a chain.

## I3. All slots in the six rows

The following list specifies the order after initialization.
Braces allow either order of their two entries. In the
descriptions with finitely many slots shown, all further
increments are zero. This follows in each case from the row
count just given, and in the infinite patterns one stops
after the padded indices of (27).

* For bad $B,M$ the group is $B_{n_b}$. The rows are
  $2a_i+1,2a_i+1$ in pairs, and $k$ is the number of
  pairs. There are $k$ ties $\{R_i,L_i\}$ in order.
  Each receives the same increment $a_i$ on both sides,
  giving columns $(a_i+1,a_i)$ on left and right.
* For bad $C,C^*,D,D^*$ the group is $D_{n_b}$. The rows
  are $2a_i,2a_i$ in pairs and $k=0$. Here all slots come
  in pairs $\{L_i,R_i\}$, with common increments $a_i$.
  Both columns have height $a_i$.
* For good $B$ the group is $B_{n_g}$, $k=0$ and the
  rows are $2a_h$. The slots are $R_1,\{L_1,R_2\},
  \{L_2,R_3\},\ldots$. Thus $R_1$ receives $a_1$.
  At each brace use $a_{2i},a_{2i+1}$ respectively,
  exchanging them just for a selected primitive pair.
* For good $M$ the group is $D_{n_g}$, $k=0$ and the
  rows are $2a_h$. At the braces $\{L_i,R_i\}$ use
  $a_{2i-1},a_{2i}$ respectively, exchanging them for
  a selected pair.
* For good $C,C^*$ the group is $B_{n_g}$ and there
  are $2k+1$ rows $2a_h+1$. There are $k$ braces
  $\{R_i,L_i\}$ followed by $R_{k+1}$. At each brace
  use $a_{2i-1},a_{2i}$ respectively, exchanging them
  for a selected pair. Add the initial one on each
  such $L_i$. The last $R_{k+1}$ receives $a_{2k+1}$.
* For good $D,D^*$ the group is $D_{n_g}$ and there
  are $2k$ rows $2a_h+1$. For $k>0$ the slots are
  $L_1,\{R_1,L_2\},\ldots,\{R_{k-1},L_k\},R_k$.
  Use the increments in order, exchanging $a_{2i}$
  and $a_{2i+1}$ at a selected brace. Add the initial
  one to every $L_i$ through $k$. For $k=0$ the
  diagram is empty.

These orders follow by substituting $c_i(L)=\mathbf1_{i\le k}$
and $c_i(R)=0$ in (27). In particular an unpaired odd tail
does not give a choice, whereas a last positive even row can
be paired with zero. The braces with unequal increments
are exactly the primitive pairs of Definition 2.21. Thus
the ordered diagrams are (8.6), (8.7) and (8.9), counting
each bad pair once. For good $D,D^*$ in positive rank
$c_i(L)>c_i(R)$ through $k$, since the left increment
precedes the right one and the left has its initial box.
No reversed endpoint can contribute, even in the second
term of I1. For good $M$ complementing the subset reverses
the colors, and the two orders of a nondiagonal pair
are exactly the two subsets so related. When no primitive
pair exists the two diagrams coincide. The bad even-length
block is always diagonal. These are all identifications by
B3, subject to the choice of half at a nonempty diagonal.

## I4. Which diagonal half

Let $n=2f>0$ and $L=R=\sigma$ of size $f$. The exchange $J_0$
in the subset model takes a subset to its complement, interchanging
the tensor factors by their underlying sets. It commutes with
$D_n$, anticommutes with a single sign change, and squares to one.
Thus its two eigenspaces are precisely the constituents of B3.

We check the convention of [C05](../../../../papers/BMSZ_JEMS_correction.tex#L315)
inside the polynomial representation. Let $2\sigma$ mean doubling
each row in multiplicity. The permutation type $S^{2\sigma}$
occurs first and once in degree
$$
        u(2\sigma)=\sum_i\binom{2c_i(\sigma)}2
                   =4u(\sigma)+f=b(E(\sigma,\sigma)|_{D_n})
$$
by F2 and B2. For uniqueness in the symmetric polynomial space,
the multiplicity list at equality in F2 must be exactly the rows,
placed on successive exponents from zero in decreasing multiplicity,
and the row permutation module has this diagonal multiplicity one.
The product of Vandermonde determinants in the columns of
$2\sigma$ generates that copy. Indeed the monomial having exponent
$row-1$ at each letter has the row multiplicities and its column
alternation is nonzero, hence generates the common constituent of
B2. The same observation applies to $\sigma$ on either half using
squared variables.

Expand one column of height $2c$ along the $c$ odd and $c$ even
exponents. A term chooses the $c$ letters carrying odd exponents.
It is the product of those variables times the two Vandermonde
determinants in the squares, with the sign of the row and column
shuffles. Thus the full vector lies in the polynomial copy of
$E(\sigma,\sigma)$ described by the two colors in F2. Taking
complements interchanges the two $c$-row groups in each column
and changes that shuffle sign by $(-1)^{c^2}$. Consequently
$J_0$ acts by $(-1)^f$ on the vector. Since the permutation
type occurs once in its first degree, its $D_n$-span is exactly
the constituent of that sign. This proves that the corrected
$j_{\mathfrak S_n}^{D_n}S^{2\sigma}$ defining type I has
exchange sign $(-1)^f$.

For use with direct induction let $H_f$ permute $f$ fixed
pairs, interchange their members and invert both signs of any
pair. Take $\eta$ trivial on pair permutations, negative on
each simultaneous inversion, and negative on ordinary interchange
in the embedding with imaginary **differences**. This is the
conjugated embedding of (8.1), since changing one sign per pair
changes ordinary to negative interchange. In any $E(L,R)$
the first inversion conditions require one selected coordinate
per pair. Interchanges act transitively on these choices,
leaving at one choice the diagonal permutation group on $f$
letters after imposing the signs of the inversions. Its invariant
space has dimension one for $L=R$ and zero otherwise by Schur's
lemma and self-duality of Specht modules. The invariant tensor
for equal shapes is symmetric by the invariant positive real
form in the permutation construction of B2. Interchanging all
pairs at once therefore has the effect of the exchange on the
chosen tensor, transported to the complementary subset. The
prescribed character gives $J_0=(-1)^f$. Thus induction to
$B_{2f}$ contains each ordered diagonal once and nothing else,
and induction **directly** to $D_{2f}$ contains only their
type I halves, once each. This also proves the paired part of (8.16) in the
character-induction usage of that formula with the corrected
embedding. For $f=0$ take one copy of the trivial type.

In the retained diagonal case of I3 the zero count is zero
and every positive level size is even. The whole restriction
has a single fixed line at nonnegative coordinates. To see its
exchange sign, decompose the subset space into orbits for the
permutation blocks. Just one orbit supports that line. It is
stable under complementation since $J_0$ commutes with the
blocks. Hence each subset there bisects each block. At such a
subset the line is the tensor of the two fixed lines under
the two products of half blocks. A blockwise exchange
identifies these identical factors. Choose a generator in one
and transport it to the other by that involution. Its tensor
then gives the same vector under exchange as under that
permutation, proving $J_0=+1$ on the fixed line. Conjugating by
$\ell$ negative signs gives $(-1)^\ell$. Thus the selected
bad type is I precisely for $\ell\equiv n_b/2\pmod2$. For good
$M$ take the nonnegative representative of the corrected
Lemma 6.6. At equality the type is I precisely for $n_g/2$
even. Away from equality this distinction is unnecessary.
All statements about a choice of half omit rank zero.

## I5. The special member and the two comparisons

Apply I1–I4 in each factor. They prove that the map of 8.3 from
the power set of primitive pairs, modulo simultaneous complement
only for $M$, is a bijection onto the actual support. Each
multiplicity is one. We now identify the special member rather
than choosing any member with an invariant line.

By F2 specialness is preserved by sign. On the retained set the
generic order of the sign twist is constant. Its first polynomial
degree, in columns of the **untwisted** label, is
$$
       2\sum_i(i-1)(c_i(L)+c_i(R))+
       \begin{cases}
                    |L|&H=B_n,\\
                    \min(|L|,|R|)&H=D_n .
       \end{cases}                                             \tag{28}
$$
This is F2 after transposition. By Y3 and F5 the minimum is
the generic order and is achieved by the unique special type.
We can therefore minimize (28) directly. On a bad factor there
is only the one selected label. For good $B$, in a tie
$\{L_i,R_{i+1}\}$ the coefficient of the first slot in (28)
is one smaller. For good $C,C^*$ this is true of the first
slot of $\{R_i,L_i\}$. For good $D,D^*$ the minimum in (28)
is $|R|$ by the strict inequalities of I3 at positive rank,
and again the first slot of $\{R_i,L_{i+1}\}$ costs one less.
In each case all unequal increments minimize independently by
keeping the larger one first. For good $M$ the first sum in
(28) is fixed. The minimum is least when all the smaller
increments of unequal pairs go to one color, precisely the
empty selection and its complement. Thus in the quotient it is
again the empty selection. This proves that the special member
is $\tau_{\check{\mathcal O}}=\tau_b\otimes\tau_\varnothing$.

For (8.11) take the **same** parameter, moved to the dominant
chamber of the integral system as necessary. All labels and
stabilizers move by conjugation. By the corrected C-3.33 and
C-3.35, with [F5](../joseph/classical.md#f5-substitution-in-the-corrected-formulas),
this special member equals the Goldie rank type of the greatest
ideal $I_\lambda$. By [C-3.26](../../../../sheaf/dag/nodes/CountingProposition326.json)
its lower-case $j$ to the ambient Weyl group is the ordinary
Springer type for the connected dense orbit of that ideal.
This is precisely the definition of $d_{\rm BV}$ on p. 6,
with regular orbit trivial. In particular no identification
from equal dimensions is used. The polynomial and flag
conventions are compared in [S9–S12](../joseph/springer.md)
and the ordinary two-color label is given by [K1–K3](../sommers/kernel.md)
at trivial character. Thus the same calculation also identifies
the usual two-row symbol of the resulting orbit. In a split
even orthogonal case this last unordered pair alone would
forget which half occurs. C-3.26 selects the connected orbit,
and [P11](../parabolic/ideals.md#p11-which-central-extension)
selects it by the actual Pfaffian value. An odd sign change in
that case changes both the branch in I4 and the value of the
Pfaffian. These comparisons keep the two orientations separate.

Finally [P9–P11](../parabolic/ideals.md) identify the diagrams
of these same greatest ideals, including the metaplectic parameter.
[M3](../parabolic/mixed.md#m3-a-pair-of-bad-rows-inserts-without-correction)
inserts columns $d,d$ for each pair of bad rows $d,d$, with
no further correction. Their combined column list is two copies
of the column list of the transpose of $\check{\mathcal O}'_b$.
Together with the good dual this is exactly (8.12), the union
being a union of columns. This works for a wholly bad or wholly
good list, for an empty insertion and when a good orthogonal
block has only the compulsory one-dimensional line.

## I6. Returning to ordered labels

For $D_n\subset B_n$ of positive rank, induction of the
restriction of $E(L,R)$ is its sum with the coordinate-sign
twist $E(R,L)$, since the two cosets give the two characters
of the quotient. When $L=R$ induction of **one half** gives
$E(L,L)$ once by B3 and reciprocity. For $n=0$ the inclusion
is equality. Induction on a product is the exterior tensor
product of the two inductions by the coset basis.

For $M$ the bad factor is unchanged. If the primitive set
is empty there is one ordered good label after induction,
also at zero. Otherwise the two ordered labels are precisely
the selections $\wp,\wp^c$ by I3. For $D,D^*$ induction
of the bad half gives $\widetilde\tau_b$, and the good factor
gives the ordered pair and its coordinate-sign twist when
$n_g>0$. At $n_g=0$ there is just the bad factor. This proves
both statements of C-8.4 with the multiplicities shown there.
