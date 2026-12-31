# Classical truncation and the two half-neutral simplifications

[Counting v4, pp. 25–26](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=25) · [Corrections C01 and C02](../../../../papers/BMSZ_JEMS_correction.tex#L163) · [#728](https://github.com/jiajunma/unipotentrepn/issues/728) · [#729](https://github.com/jiajunma/unipotentrepn/issues/729) · [#769](https://github.com/jiajunma/unipotentrepn/issues/769) · [Color conventions](signatures.md) · [Parabolic truncation](maximal.md) · [Exceptional factors](exceptional.md)

We need multiplicity one **on the support selected in Y5**.
One can prove this for every classical parabolic using a
strict inequality for sums of squares. The argument for the
special label uses the action of a longest square. These give
two separate tests, applicable before counting any real forms.

## F1. Change of generic order under sign

Let $H$ be any finite Weyl group, $w_*$ its longest element,
$E$ an ordinary irreducible, $E^-=E\otimes\varepsilon$ and
$r_E$ the scalar of the sum of the reflections. We have
$$
                          a_{\rm L}(E^-)-a_{\rm L}(E)=r_E.     \tag{1}
$$
Work as in U4–U5 with $t=v^{-1}$ and $q=t^2$. On the generic
simple of $E$ the square $H_{w_*}^2$ acts by $t^{2r_E}$.
Indeed the longest element exchanges simple directions up to
sign, so its Hecke lift intertwines the corresponding generators
by the two descent formulas. The square is central. The
multiplicities of the generator eigenvalues $t,-t^{-1}$
are the ordinary ones by the spectral idempotents regular at
one. In a reduced word for $w_*$ conjugating each letter by
its prefix gives every reflection once, so the determinant
of the square is $t^{2r_E\dim E}$. Here $r_E$ is rational
by taking the ordinary trace and integral by the integral
regular matrix of the reflection sum. The remaining scalar
has finite order and specializes to one, proving the assertion.

Write $s_E(t)$ for the Schur element in this parameter.
On the generic simple,
$$
              \sum_w H_w H_{w^{-1}}=(\dim E)s_E(t)\,1 .
$$
Indeed the sum is the product of the two legs of the
inverse trace tensor in U5. In a matrix block use the dual
bases of matrix units and $s_E(t)$ times the transposed
units, using that the trace pairs distinct blocks to zero.
Substitute $w=w_*u$ in the sum. Length subtraction gives
$$
 H_{w_*u}=H_{w_*}H_{u^{-1}}^{-1},
 \qquad H_{u^{-1}w_*}=H_u^{-1}H_{w_*}.
$$
At parameter $t^{-1}$ the substitutions $H_s\mapsto H_s^{-1}$
and $H_s\mapsto-H_s$ both preserve the defining relations
into the algebra at $t$. For the first, invert the braid
words and use the inverted quadratic relation. For the
second use the common length of both words. Their ordinary
labels upon precomposing the module are $E,E^-$ respectively
by specialization and U5. Consequently the inner sum of
$H_{u^{-1}}^{-1}H_u^{-1}$ acts by $(\dim E)s_E(t^{-1})$,
and the second substitution gives $s_{E^-}(t^{-1})=s_E(t)$
since the two signs cancel. We obtain
$s_E(t)=t^{2r_E}s_{E^-}(t)$. The numerator of the generic
degree is the same for both. Taking orders in $q$ proves (1).

## F2. The first symmetric degree in classical type

For a partition $\rho$ written in rows put
$u(\rho)=\sum (i-1)\rho_i=\sum_j\binom{\rho'_j}{2}$ and
$c(\rho)=u(\rho')-u(\rho)$. In the permutation space on
$m$ letters the first symmetric degree for $S^\rho$ is
$u(\rho)$. Indeed group the monomials by the multiplicities
of their exponents. Each orbit is $M_\kappa$ of B2, with
$\kappa$ these multiplicities in decreasing order. Occurrence
of $S^\rho$ forces a zero-one matrix with margins
$\kappa,\rho'$ by B2. Thus the first $i$ entries of $\kappa$
sum to at most $\sum_j\min(i,\rho'_j)=\sum_{j\le i}\rho_j$.
Assigning the largest multiplicities to the smallest distinct
nonnegative exponents minimizes the degree by exchanging
inverted assignments. The degree is therefore at least
$u(\kappa)\ge u(\rho)$ by summing the complementary tail
bounds. Equality is attained in $M_\rho$. The fixed line
has no effect, since splitting off its polynomial powers
cannot lower the first occurrence on the complement.

The transposition sum acts by $c(\rho)$. To verify this in
$M_\rho$ take the ordered row sets of a filling and apply
the column antisymmetrizer. This gives a vector in the
common constituent of B2, since it generates an image of
$N_{\rho'}$. Its coefficient at its initial row sets is
one because the row and column stabilizers intersect
trivially. After applying the transposition sum, a pair
in one row contributes one, a pair in one column contributes
minus one, and all others contribute zero. Indeed for a pair
in different rows and columns the new row sets no longer
have the original intersection counts with each column.
For a pair in a common column the unique matching column
permutation is the transposition. Thus the scalar is the
number of row pairs less the number of column pairs.

In $B_m,C_m$ write $R,S$ for the **row** partitions of
the two colors in B3, so their column lists are
$\lambda=R',\ \mu=S'$. Set $p=|R|$, $d=|S|$. We have
$$
 \begin{aligned}
 b_E&=2u(R)+2u(S)+d,\\
 r_E&=2c(R)+2c(S)+p-d,\qquad E^-=(S',R').
 \end{aligned}                                                \tag{2}
$$
For the first formula take the diagonal weight with odd
exponents on the $d$ second-color coordinates. Factor out
their product, leaving polynomials in the squares on each
color. The preceding calculation and the weight-space
equivalence of B3 apply. For the scalar take the trace
on the sum of all weight spaces. A swap between different
colors has zero diagonal block. Within each color the two
reflections for a pair agree since changing both signs
acts trivially. The coordinate reflections give $p-d$.
Finally determinant multiplies by permutation sign and
the product of coordinate signs. These transpose the
partitions by B2 and exchange colors by B3.

In $D_m$ the first formula replaces $d$ by $\min(p,d)$.
Indeed a polynomial representation of the larger signed
group restricts to the even subgroup, and by B3 an
occurrence comes from precisely the ordered choices.
When $R=S$ both halves occur from the same module. For
$r_E$ omit $p-d$ since only the paired reflections remain.
Their sum is central even in the larger group, so the
same calculation gives the scalar on each half. Sign
now transposes the two partitions up to exchange. There
is no need to choose between equal-pair halves for the
degree calculation.

These formulas and B2 for symmetric groups give
$b_{E^-}-b_E=r_E$ in every classical factor. By (1)
the difference $b-a_{\rm L}$ is preserved by sign. In
particular a special type stays special. This includes
the empty and rank-one factors and extends to products
by B1.

## F3. Strict increase for a nonextremal coloring

Fix a standard parabolic $P$ of a classical factor, and let
$E$ occur in its sign induction with $a_{\rm L}(E)=n_P$,
the number of its positive roots. We shall use the following
consequence of Y3 repeatedly. If any other parabolic $Q$
has sign on restriction of $E$ then $n_Q\le n_P$. When
working in type $D$ with an equal pair, it suffices for
this test to find sign on the **whole** restriction from
the larger group. If it occurs only in the other half,
conjugate $Q$ by a sign change normalizing the simple
system and exchanging the two tips. This exchanges the
halves and preserves $n_Q$. In particular we may first
work on the whole restriction.

Every standard parabolic is of the form in B4. In a chain
break at the omitted edges between coordinates, leaving
the terminal segment signed if its sign generator is
present. In type $D$ with both tips present take the
connected tail through the fork as the signed block,
of size two if isolated from its preceding chain.
With at most one tip present choose the corresponding
ordinary chain, conjugating by a last sign change if
necessary. Missing generators separate consecutive
blocks, including singletons. The resulting sizes
may be permuted together with their coordinates by
conjugation. For a pure symmetric group just use the
ordinary blocks.

For a coloring with nonzero sign space take the ordinary
sizes $l_i+r_i$ of B4. Include one extra position $*$ of
size $k$ for a signed block, with all its letters of the
required color, choosing this color if there are two
possibilities. For $k=0$ leave it empty. In the symmetric
case there is just one color and no extra position.
The number of positive roots is
$$
       f=\sum_i\binom{l_i+r_i}{2}+
       \begin{cases}
       k^2 & B,C,\\
       k(k-1) & D,\\
       0 & A .
       \end{cases}                                            \tag{3}
$$
Count the pairs in ordinary blocks, two roots per pair
in a signed block and an extra root per coordinate in
$B,C$. Padding with zero ordinary sizes is allowed.

For either color consider its list $z$ including $*$ if
assigned to it. By B2 and B4 its decreasing rearrangement
has partial sums bounded by the column partition $\gamma$
of that color and equal total. Pad both with zeros using
additional ordinary positions. Keep the other color
fixed for the moment. There is a permutation $y$ of
$\gamma$ such that
$$
                    \nabla_z f\cdot (y-z)\ \ge\ 0 .
$$
Indeed order positions by decreasing derivative, and
place the largest column lengths first. Every prefix
sum of $y-z$ in this order is nonnegative by the bound
on arbitrary subsets, and the total is zero. Multiply
the prefix sums by consecutive derivative differences
and add. Expanding (3) now gives
$$
 f(y)-f(z)=\nabla_z f\cdot(y-z)
       +\tfrac12\sum_{i\ne *}(y_i-z_i)^2
       +(y_*-z_*)^2 ,
$$
omitting the last term where absent. This is strictly
positive if $z$ was not a permutation of $\gamma$.

Make this replacement successively on the colors,
recomputing the derivatives. At the end the two lists
are precisely the column lists in some orders. The new
sizes define a parabolic by B4, allowing a missing
signed tail and $D_1$ as a singleton. Its sign occurs
by the equality construction of B2 and B4. If either
original list failed to be its column list up to
permutation, (3) has strictly increased, contrary to
Y3. Thus **each** contributing coloring has exactly
the column lists and contributes one dimension for
its coloring orbit. This already proves the symmetric
group case.

## F4. Uniqueness of the orbit of colorings

Keep the assignment of the signed block fixed. Two
ordinary positions cannot have $l_i>l_j$ and $r_i<r_j$.
Exchanging their second-color entries preserves the
column lists and strictly increases (3) by
$(l_i-l_j)(r_j-r_i)$. Thus the pairs are totally ordered
coordinatewise. After the signed entry has been removed
from its assigned list, the two decreasing lists are
paired in order. The original block sizes determine
where each pair goes since equal sums of comparable
pairs imply identical pairs. This gives at most one
coloring orbit, including the case of no signed block.
It proves the assertion for $B,C$ and for either
ordinary chain of $D$.

For $D$ with $k>0$ assume both assignments contribute.
Then $k$ is an entry of both column lists $\lambda,\mu$.
Write the lists in decreasing order padded by zeros.
Put
$$
 B=\sum_i\left(\binom{\lambda_i}{2}
                    +\binom{\mu_i}{2}\right),\quad
 C=\sum_i\lambda_i\mu_i .
$$
The ordinary paired list with no signed tail gives
a sign occurrence of size $B+C$ in positive roots,
so $B+C\le n_P$. Delete the first occurrence of $k$
in $\lambda$, at position $p$. The loss in the paired
product is
$$
          L_\lambda=\sum_{i\ge p}
                         (\lambda_i-\lambda_{i+1})\mu_i .
$$
The signed block adds $\binom{k}{2}$ beyond its entry
in $B$, hence $n_P=B+C-L_\lambda+\binom{k}{2}$.
Interchanging colors gives the same identity with
$L_\mu$. Consequently both losses are at most
$\binom{k}{2}$.

Put $a_i=\min(\lambda_i,k)$ and $b_i=\min(\mu_i,k)$.
Their differences vanish before their respective first
$k$ and agree with the original differences afterwards.
Thus
$$
 \begin{aligned}
 L_\lambda+L_\mu
 &\ge\sum_i\big((a_i-a_{i+1})b_i+(b_i-b_{i+1})a_i\big)\\
 &\ge\sum_i(a_i b_i-a_{i+1}b_{i+1})=k^2.
 \end{aligned}
$$
The second difference is a sum of products of nonnegative
drops. This contradicts $2\binom{k}{2}<k^2$. Even on the
whole restriction there is at most one contributing
orbit. This proves multiplicity one for each retained
simple, with the two split labels kept distinct.

## F5. Substitution in the corrected formulas

Return to $P=H_\nu$ and write $x,t,s,\mathcal J,d_E$ as
in Y3–Y5. For a classical integral group, $x$ is special
by Y3 and $t$ is special by F2. Thus $s=t$. F3–F4 on
$E^-$ give $d_E=1$ for every $E$ in the support of
$\mathcal J$, since sign on restriction of $E^-$ is
the invariant space on $E$. For products apply B1
and the equality criterion at the end of E11. For an
arbitrary group at half a dual neutral element E10–E11
give exactly these conclusions on every exceptional
factor too. A conjugation used to make the parameter
dominant just transports all the spaces by the same
element. The empty product gives the single trivial
label with one invariant.

Consequently in both ranges C-3.33 identifies the
ambient module with induction of the **sum of the
distinct** types of C-3.34, and C-3.35 there uses
$t$ itself. For any finite $H$-module $V$ the maximal
cutoff $\mathcal A$ of Y5 gives
$$
        \sum_{E\in\mathcal A}d_E[E:V]
             =\sum_{E\in\operatorname{supp}\mathcal J}[E:V],
$$
where $[E:V]$ denotes the multiplicity of $E$ in $V$.
Indeed Y5 identifies exactly the nonzero weights
inside $\mathcal A$. Thus either a bound or an equality
with the weighted sum specializes as written. This
calculation does not require an equality hypothesis on
$V$. For general parameters use Y5 with the weights
and $s=\operatorname{sp}(t)$, as E9 shows why each
qualification is needed.
