# Detecting every kernel before the next row

[JAMS 4.6–7 and 10.7–9](https://doi.org/10.1090/jams/1082) ·
[#691](https://github.com/jiajunma/unipotentrepn/issues/691) ·
[#694](https://github.com/jiajunma/unipotentrepn/issues/694) ·
[the stable growth argument](../ac/detection.md) ·
[central transfer](../ac/oscillator.md)

## K1. Which orbit and which centre

Use the full matrix group on the complex Lie algebra, including
both orthogonal components, and its invariant enveloping
algebra. For a dual diagram $\check{\mathcal O}$ use the
half-neutral central character of (2.2), and write $I$ for the
greatest proper **stable** ideal over this character. Indeed
this is the invariant restriction of the character on the
shifted Verma line. On each Jordan chain the eigenvalues of
the neutral element divided by two form the string from
$(r-1)/2$ to $(1-r)/2$ in steps of minus one. Passing to
Cartan coordinates retains the positive entries and half
the zeros rounded down. A possible last sign in type $D$
does not affect invariant words. Z1 and E1 of the
[central trace proof](../parabolic/trace.md) identify the
ideal with the intersection of the translates for an exact
central extension.

By PB2 the variety of this ideal is the full closure for
the diagram (M), for the good parameter by the reduction
including the empty list. For clarity on the identification
with 4.5, write the positive good rows in order. In
$B,D,D^*$ first put the single column $r_1+1$ for nonempty
input, then make pairs starting at the second row. In
$C,M,C^*$ pair from the first row. The equal pairs are
unchanged and the strict positive pairs $(x,y)$ give
$(x-1,y+1)$. An unpaired even row gives $(x-1,1)$
and an unpaired odd one $(x-1,0)$. In fact the even rows
are those of $B,M$, where comparison with zero gives
the primitive adjustment. The odd singleton in the other
types gives the tailed adjustment. Empty $B$ gives one
column of height one and the other allowed empty inputs
give no columns. These are exactly the columns of
[M4](../parabolic/mixed.md), hence (M) is the diagram of
4.5. This proves 4.6. For the mixed application keep (M)
with all bad pairs reinserted, and for linear factors use
PB3. The stable zero set is the union of the selected
connected closures where there are two. On a fixed
exact-centre extension use instead the selected closure
of FC3.

For a nonempty good input delete the first dual row.
By M4, writing $p$ for the first target column,
$N,n$ for the target and new source dimensions, the
difference $d=n-N+p$ is zero except for a positive equal
initial pair of the alternating target, when it is one.
The remaining columns with $d$ added to the first
remaining slot are exactly the smaller columns. The
full moment criterion of 4.4 is $n\ge N-p$, so this
proves 4.7, including any permitted balanced complex
starred case without an occurring painting. At an empty
input the orbit is zero, the first rank is zero and
the descent is zero on the prescribed source. This
includes the conventional $D,D^*$ descent to the
single row $[1]$.

## K2. An actual simple top

In the six isometry rows let a nonzero finite-length pair
have the invariant central action of K1 and the full bound
$\overline{\mathcal O}$ of K1. The same argument applies
to the compact-finite vectors of a given smooth action
of finite length on those vectors. Its annihilator $J$
is the annihilator on the whole smooth space, since
the differentiated words are continuous and the vectors
are dense. Every two-sided ideal in $U$ is invariant
under the connected inner action. On each finite word
space its intersection is stable under all commutators
with letters, hence under their exponentials, which
generate the connected group by local coordinates.
Thus its stable core $J^{\rm st}$ is a finite intersection.
By Z1 it is contained in $I$ because it is proper and
contains the invariant kernel. Its symbol zero set is
the union of the full translates of the one for $J$
by E1. In particular
$$
  \overline{\mathcal O}=V(\operatorname{gr}I)
       \subseteq V(\operatorname{gr} J^{\rm st})
       \subseteq \overline{\mathcal O}.
$$
Therefore $V(\operatorname{gr}J)$ meets the actual full
orbit. By 8.2 the cycle is nonzero. This conclusion holds
also for each nonzero subquotient. Indeed the invariant
central equalities descend to subquotients and the
annihilator bound persists since the annihilator can only
increase. Positive ranks add by B6.

## K3. Strictness at fixed support

For a right Noetherian algebra $R$ on which a group acts
through finitely many permutations on ideals, suppose
products of nonzero stable two-sided ideals are nonzero.
Then every nonzero stable ideal has an element $c_0$
whose left multiplication is injective by
[N3](../ac/detection.md#n3-a-strict-growth-argument-with-a-finite-group-of-components).
We give a short comparison needing only equality of the
two symbol zero sets. Let $R$ be a word-filtered quotient
of $U$ and $B=R/L$ a nonzero quotient by a stable ideal
with this equality. Put $h(j)=\dim F_j R$,
$k(j)=\dim F_j B$. If $L\ne0$, the injective left
multiplication by such a $c_0\in L$ of degree at most
$s\ge1$ gives
$$
                        k(j+s)\le h(j+s)-h(j).
$$
On the other hand the kernel of
$\operatorname{gr}R\to\operatorname{gr}B$ is nilpotent.
Each homogeneous generator vanishes at all closed points
by the support equality, and use FA2–3 for a finite list
and a common power. The finite filtration by powers of
this kernel has successive modules generated over
$\operatorname{gr}B$ by a finite total of $b$ homogeneous
vectors of nonnegative degrees. Thus $h(j)\le b k(j)$
at every $j$. With $b$ enlarged to at least two, this
forces $h(j+s)\ge b\,h(j)/(b-1)$, contradicting
the polynomial upper bound given by the PBW monomials.
Hence $L=0$.

## K4. The full invariant ideal

Assume in addition simplicity of the pair or topological
irreducibility of the given smooth action. Set
$R=U/J^{\rm st}$ as in K2. This is right Noetherian
since its graded is a quotient of a polynomial algebra
and finite homogeneous ideal generators lift by degree
induction. The matrix group acts through the component
group on the set of ideals. A nonzero stable ideal in $R$
acts nontrivially on the original module. Otherwise its
preimage would be contained in $J$ and by stability in
the core. Its image span is stable under the Lie algebra
and the entire compact group in the pair case and invariant
under the whole group in the smooth case by covariance.
Here the adjoint action factors through the matrix action
even in the genuine case. The span is therefore the whole
pair or is dense on the smooth space. Any other nonzero
stable ideal has a word acting nontrivially. Such an
operator cannot kill that span, by continuity in the
second case. This proves the stable product hypothesis
of K3.

Take $L=I/J^{\rm st}$. The equality of supports is K2.
We conclude $I=J^{\rm st}$, in particular $I$ annihilates
the original module. In good even orthogonal type of
positive size the even number of odd dual rows supplies
at least two zeros before passing to Cartan coordinates.
Thus the two central extensions coincide by FC1 and the
greatest exact ideal is already stable. Since $J$ could
have a priori been defined only over the invariant kernel,
note that it **contains** $I$ by the conclusion just
proved, and hence contains that exact kernel too.
The exact ideal is maximal among proper ideals, so
$J=I$. In the other good types the same conclusion follows
since the full centre is invariant, including the trivial
rank cases. Together K2 and K4 give 10.8 without any
assertion about irreducibility on restriction.

## K5. Using both projections

In the setting of K2, a surjection on finite-length pairs
preserving the total top rank has zero kernel. A nonzero
kernel would contribute a positive integer by K2 and B6.
In fact total top rank bounds the composition length.
This applies already when the ranks agree **after**
forgetting all marks. The central scalar must hold on
the source of the surjection. In using (3.16) start
at the specified scalar character of the seed. By O6
the equality on the central words holds inductively
on the full polynomial quotient at every good row.
V6 and compact density give the same action on each
of its analytic quotients. Once 10.2 applies, the
algebraic-to-smooth and smooth-to-integral maps are
surjections with identical top ranks. Both are
isomorphisms on compact-finite pairs. The second is a
quotient of two spaces with the same projective tensor
representatives. Its closed kernel has dense compact-finite
part by compact approximation, hence is zero. The quotient
topologies therefore agree. This comparison does not
assume nonvanishing. If the geometric cycle is zero
the bounded pair itself is zero by K2.
