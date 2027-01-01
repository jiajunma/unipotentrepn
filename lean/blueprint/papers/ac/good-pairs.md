# The good part of JAMS Theorem 2.1 on pairs

[Fixed signature proof](../../src/chapters/written_goodcount.tex) · [JAMS 2.1](https://doi.org/10.1090/jams/1082) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498)

## PG1. The input from the painted construction

Use the full compact group. A simple object is a simple admissible pair, with the prescribed character on the deck kernel. Fix every one of the twists in [H1](histories.md#h1-the-data-passed-to-the-next-step). For each label the input to the count consists of a simple pair, its polynomial presentation, its membership in the packet, its predicted stabilizer class, its invariant positive form and separation from the other labels at this signature.

Here is the order of proof. At a seed use the line itself. At the first new row [the integral calculation](../../src/chapters/written_paintednorm.tex) gives a positive quotient, at this stage possibly zero. [The two rank sums](../../src/chapters/written_paintedcycle.tex) give the predicted first cycle on the quotient by (DC1)–(DC5) and the [scalar Rallis lower bound](rallis-pairs.md), with the finite projectors of T7 below the doubling range. By H4 this cycle is nonzero. Orthogonal splitting in each finite compact type and the forward implication of [the polynomial graph theorem](../../src/chapters/written_polyhowe.tex) give simplicity. The projection from the polynomial quotient is onto by compact projection and has zero kernel by O6a and N5 applied on its source. This proves the polynomial presentation used at a shorter list in GR2. N4 identifies the ideal. In comparing two labels, B6 and H7p recover the appropriate signs before the reverse implication of the same graph theorem is applied. It identifies the predecessors and the inverse descent recovers the labels. The starred labels are separated already by their signed diagrams. This is induction on the number of positive rows with no upper bound on the packet.

## PG2. The two base tests on arbitrary pairs

The [augmentation calculation](augmentation.md) gives the ideal and
membership criteria on arbitrary pairs. Under commutation of the full
compact image on all members, the tested characters classify the
actual sector quotient. Identifying the paper ideal for each group
and checking the character parameters are separate steps.

For the zero-dimensional space, [the seed classification](seed.md) proves exhaustion directly from rationality on the full cover and identifies the quotient in each sector. The argument below also concerns the zero orbit on a larger space.

Let an arbitrary simple pair be killed by the specified greatest stable ideal. [SR4](single-reduction.md#sr4-central-action-quotient-and-support) gives its bound and [N2](detection.md#n2-detecting-any-nonzero-bounded-module) forces a nonzero coefficient. Thus the empty signed fibre excludes a simple. For the zero orbit the H2 columns give the empty parameters, the allowed single rows of $B,C,C^*$ and $(x,1)$ in $D,D^*$ subject to the dual partition rules. In each case the half-neutral parameter is $\rho$ up to invariant evaluation. The augmentation ideal is stable, contains the central kernel and has scalar quotient, so equals the required ideal by Z1.

The compact span of any nonzero vector is now the whole module. Its differential is zero. The full compact component characters are one determinant for each nonzero ordinary orthogonal factor and the prescribed deck sign in rank zero. The connected factors act trivially. The representation is a line because these finite components commute. Its coefficient at zero is the line itself, by adding the finite filtration quotients. The fixed-signature bijections in [ordinary type](../../src/chapters/quasi.tex) and [starred type](../../src/chapters/quaternionic.tex) identify these lines with exactly the labels of PG1. This also proves multiplicity one for the induction of OD1.

## PG3. Coverage of the two starred rows

At a positive tie of a designated pair the two new columns are odd while all signed quaternionic columns are even. Use PG2. Otherwise every boundary in a signed top orbit has codimension at least two by [OS1](divisors.md#os1-the-rank-differences). In its notation $w_i$ is even. If the boundary is nonempty some $w_i$ is positive. On all such indices $a_i+b_i\ge1$. Leaving zero and returning to it therefore gives at least $2+4=6$ in the formula for the full dimension drop.

Choose a nonzero coefficient of a given simple by HC4g. It contains an admissible line by OF4. There is at most one such line at that orbit by M1, and PG1 supplies it by the signature-preserving bijection in [the starred diagram proof](../../src/chapters/quaternionic.tex). The two simples are isomorphic by the diagonal lifting argument of [OR4](rigidity.md#or4-simplicity-and-uniqueness), applicable by the codimension estimate. This proves coverage on pairs. [PC1–PC6](exhaustion.md) treat the four ordinary types.
