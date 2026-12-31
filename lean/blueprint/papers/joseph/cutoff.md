# Closed sets and surviving cells

[Counting v4, pp. 24–26](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=24) · [The special type](special.md) · [#724](https://github.com/jiajunma/unipotentrepn/issues/724) · [#725](https://github.com/jiajunma/unipotentrepn/issues/725) · [#726](https://github.com/jiajunma/unipotentrepn/issues/726) · [#727](https://github.com/jiajunma/unipotentrepn/issues/727)

Use $H=W(\Lambda)$ for the integral group and $\widetilde W=W_\Lambda$
for the group preserving the coset. Write $Z(X)$ for the PBW
variety of the annihilator of a module. All filtrations on the
algebra use word length, with $F_{-1}=0$.

## Z1. The class space cut out by annihilators

For any exact sequence with submodule $X$, middle $Y$ and
quotient $V$, let $I,J$ annihilate $X,V$ respectively.
Then $IJ$ annihilates $Y$, since $J$ sends $Y$ into $X$.
Take the full annihilators for $I,J$. Their graded ideals
multiply into the graded ideal of $\operatorname{Ann}Y$
by taking products of lifts in the two filtered pieces.
Conversely $\operatorname{Ann}Y\subset I\cap J$ gives the two
inclusions of graded ideals. Taking zero sets gives
$$
                        Z(Y)=Z(X)\cup Z(V).
$$
For the zero module the unit ideal gives the empty set.
It follows by finite length that for any bound $\mathcal S$
the objects with $Z(X)\subseteq\mathcal S$ form a Serre
subcategory. Its complexified class group embeds as exactly
the span of the selected simple classes, since multiplicities
in a composition series give the coordinate functionals on
both groups.

For every finite-dimensional $F$ one has
$Z(F\otimes X)\subseteq Z(X)$. To prove this put
$I=\operatorname{Ann}X$. The diagonal action induces
$$
 U\longrightarrow E=\operatorname{End}(F)\otimes(U/I)
$$
with kernel $\operatorname{Ann}(F\otimes X)$ by taking
matrix entries on $F$. Give $E$ the filtration from $U/I$
and let $U$ act by left multiplication via the displayed
map. A Lie letter acts on the graded module by multiplication
on the second factor, since the other term has degree zero.
Thus $\operatorname{gr}E$ is a finite sum of copies of
$\operatorname{gr}(U/I)$ and is killed by $\operatorname{gr}I$.
Give the image the induced filtration. Its graded module is
a submodule, finite by polynomial noetherianity. This is a
good filtration on the cyclic quotient by the kernel. To
compare with the quotient filtration, lifting homogeneous
generators and subtracting symbols by induction shows that
each filtration lies in the other with a bounded delay $c$.
A homogeneous symbol $f$ of degree $r$ killing the induced
graded module has a lift sending every induced piece $j$
to piece $j+r-1$. Its $k$-th power sends quotient piece $j$
to quotient piece at most $j+kr-k+2c$. For $k>2c$ the
power $f^k$ therefore kills the quotient graded module.
This proves the required inclusion of zero sets, also for
zero factors.

These arguments apply to both the highest weight and the
full pair categories of T2. The allowed finite tensors stay
in the categories by W3 and T2, and a central projection
is a summand. Thus the indicated class subspaces are stable
under every allowed tensor, including virtual sums, and
every generalized central projection. This is the support
property needed for C-3.27 and for real pair cutoffs.

## Z2. Evaluating the cutoff

Take an invariant closed nilpotent set $\mathcal S$.
At a regular dominant point $\eta$ in the coset the value
of $c_w$ is $[L(w\eta)]$. Its annihilator belongs to the
left cell of $c_w$ by C-3.17. By X5 its PBW variety is
$\overline{O_{\Lambda,w}}$, so membership of the value
in the selected class space of Z1 is equivalent to
$O_{\Lambda,w}\subseteq\mathcal S$ by closedness.

For any family, membership of this one regular value implies
membership of all its values by the averaging calculation
of W4. The required virtual orbit tensors are available
by W2, and Z1 gives both stability assumptions. In particular
the assertion includes parameters off the dominant chamber
and all singular shifts. Conversely membership everywhere
includes the chosen point. The defining linear equations
for a coherent family in the subspace are precisely the
old equations with all values in the subspace, by the
inclusion of Z1. This proves C-3.28.

The same averaging calculation gives a useful stronger
conclusion. Where ordinary evaluation at $q$ is onto the
central block, lift any selected class to a family, then
average over $W_q$. By W4 its average belongs throughout
to the selected class space, still with the given value.
The kernel of evaluation on the selected families is the
kernel of this averaging projection. Indeed evaluation
is unchanged by the average, and for a zero value W4
applied to the zero subspace gives zero average. Thus
evaluation identifies the coinvariants, or equivalently
the invariants, with the whole selected block. Here
$x-e x$ is an average of $x-hx$ and each difference is
killed by $e$, the averaging projector. In the highest
weight case surjectivity also follows directly from the
Verma families since their values span any one block.

## Z3. Strictness and the two actions

Suppose the principal left span of $c_u$ strictly contains
that of $c_v$. At a regular dominant point C-3.19 gives
inclusion of the corresponding primitive ideals in that
order. Taking associated gradeds and using X5 gives
$$
                 \overline{O_{\Lambda,u}}
                    \supseteq\overline{O_{\Lambda,v}} .
$$
By the strict order drop in L7 the first degree at $v$
is strictly larger than at $u$. The dimension formula
of X5 makes the displayed inclusion strict. For equal
spans the ideals agree and so do the closures. This proves
C-3.29. The identical argument applies to any two ideals
at a common singular dominant parameter via their live
cells, by C-3.17 and C-3.19.

At the chosen regular point the simple family values
are the entire simple basis without repetitions. By Z1
a combination lies in the selected class space exactly
when the coefficients of all excluded simples vanish.
By Z2 this proves (3.21) for the whole coherent subspace.
By the inclusion just proved, a left arrow from an
allowed label can only reach an allowed label. Hence
the span is stable on the left. Right translation by
$\widetilde W$ only reindexes the values, and W4 shows
that it preserves coherence. Thus the cutoff is stable
under $W\times\widetilde W$, including the possibly
larger coset stabilizer. This proves C-3.30.

## Z4. Decomposing the bimodule

Restrict the right group to $H$. By Z3 the selected
labels are closed under both arrow systems. They form a
union of entire double cells. Order them with strictly
reached cells first by successively removing a cell
with no remaining strict successors. The process terminates
because the order on components of the finite graph has
no strict cycle. Filter the selected space by these initial
segments. Each new quotient is the double cell module:
the principal span of that cell meets the preceding space
in precisely its strict lower span, by the common basis,
and the cell fills the remaining quotient.

X3 gives the bimodule of each quotient. Its family is
selected precisely when the orbit of its unique special
member belongs to the bound in C-3.31 by Z2, with each
such family occurring once. An invariant complement at
each step is obtained by averaging any projection over
$W\times H$. Consequently the entire selected bimodule is
$$
          \bigoplus_{\sigma\in\operatorname{Irr}_{\mathcal S}(H)}
                       \operatorname{Ind}_H^W \sigma\otimes\sigma ,
$$
with inverse right multiplication. This proves C-3.32,
including the zero subspace and the full nilpotent set.
