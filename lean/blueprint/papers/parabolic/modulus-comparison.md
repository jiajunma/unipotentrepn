# From the determinant factor to the parabolic modulus

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The Levi-first measure](triangular-haar.md) ·
[The Iwasawa integral convention](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaFlag.lean)

## Comparison at a specified element

For $C$ a real linear automorphism of a finite-dimensional real space
write $d(C)=|\det_{\mathbf R} C|$ as a nonnegative real number.
Its image in the extended nonnegative reals is exactly the factor
$J(C)$ of the radical change of variables. It is positive since the
determinant is a unit. Determinants multiply under composition,
so $d(1)=1$, $d(CD)=d(C)d(D)$ and $d(C^{-1})=d(C)^{-1}$.
In particular this accounts for the zero-dimensional radical.

Let $P$ be a locally compact Hausdorff topological group with Borel
structure and Haar measure $m$. Suppose for one $p\in P$ we have
$(R_p)_*m=J(C)m$, where $R_p(y)=yp$. Then
$$
                \Delta_P(p)=d(C).                         \tag{J89}
$$
Indeed $J(C)m=d(C)m$, as can be seen on every measurable set.
The modular character is the Haar scalar factor of $(R_p)_*m$
relative to $m$. The scalar factor of $d(C)m$ is $d(C)$ times
the factor of $m$ relative to itself, hence $d(C)$. For any other
left Haar measure on this same second-countable group the right
pushforward is therefore multiplication by $d(C)$ as well. This
comparison involves no assumption about the total mass of $P$.

Take the chart $q$ and the measures of the preceding translation
argument. The left coordinate identities and homeomorphism give a
Haar measure. If right translation by $p$ is represented in this
chart by $(l,X)\mapsto(ll_0,Z(C^{-1}X,A))$, the pushed measure
satisfies exactly the hypothesis of (J89). This computation uses
the action on the actual real coordinate space. In particular the
absolute determinant of a complex space viewed as a real space must
be computed in real coordinates.

## The Iwasawa input and the square root

Take a subgroup $P$ of an ambient group $G$ and a function
$\delta:G\to\mathbf R_{\geq 0}$ agreeing on $P$ with these
determinant factors. Given the right coordinate identity for each
$p\in P$, test the pushforward formula on any nonnegative measurable
function. It gives
$$
 \int_P f(yp)\,dm(y)=\delta(p)\int_P f(y)\,dm(y).           \tag{J90}
$$
This is precisely the project's Iwasawa modulus hypothesis. The
identity holds for the original chart measure, and also for any left
Haar normalization once the comparison above applies. The restriction
of $\delta$ is multiplicative by (J89). The positive square root of its
real value is multiplicative too, its square is the determinant
factor, and inversion gives the reciprocal. Thus the group and
integration formulas fix the direction before normalization. No
quotient of a covering kernel is used.

The actual chart, both coordinate identities for each flag and
the evaluation of this real determinant on the specified classical
groups remain to be supplied. The comparison alone does not construct
the induced module or prove its associated cycle formula.

The [moving Gram projections](projector-flag.md) supply the quotient target for a full stabilizer with compact representatives.
