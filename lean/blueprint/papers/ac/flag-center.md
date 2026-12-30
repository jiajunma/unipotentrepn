# The two central evaluations and the selected flag

[AC companion](README.md) · [#641](https://github.com/jiajunma/unipotentrepn/issues/641) · [#18](https://github.com/jiajunma/unipotentrepn/issues/18) · [#15](https://github.com/jiajunma/unipotentrepn/issues/15) · [Counting v4 2.3 and 2.17](https://arxiv.org/abs/2205.05266v4) · [JAMS §§2 and 12](https://doi.org/10.1090/jams/1082) · [Mixed top ideals](mixed-pbw.md)

In types $D,D^*$ distinguish the ideal for the full matrix group in JAMS (2.2) from the ideal at a specified extension of the character to the center in Counting §2.3. We identify the extension carried by a given parabolic component without imposing an independent convention on the two labels of a very even diagram.

## FC1. Splitting the ideal

Let $\dim V=2n>0$ with symmetric form $B$. Write $Z$ for the center of $U=U(\mathfrak{so}(V))$ and $Z_0$ for the full orthogonal invariants there. In shifted Cartan coordinates choose the central word $p$ evaluated by $\prod_i\lambda_i$. Then
$$
                       Z=Z_0\oplus p Z_0 .
 \tag{FC1}
$$
Here is the construction. By [Z4](trace.md#z4-singular-rows-and-an-optional-center-check) the central polynomial map is injective and its image is invariant under all even sign changes and permutations. Splitting a polynomial into monomials, the exponents have all the same parity when it is invariant under even sign changes. In the odd part factor out the coordinate product. In both parts what remains is symmetric in the squares, hence lies in the image of $Z_0$. For the missing product itself use the coefficient of a fixed volume form in the $n$th exterior power of the alternating form $B(x-,-)$ for a skew matrix $x$. The polynomial is special orthogonal invariant and changes sign under a reflection. Its restriction to the trace-dual Cartan is a nonzero multiple of the coordinate product by expansion in the paired basis. Normalize this multiple to one. Symmetrizing gives a central word since Lie commutators differentiate the invariant polynomial. Its leading evaluation is the required product, by Z4. The lower terms are anti-invariant under the last coordinate change by transport of the Cartan and positive roots. Such a term has degree at least $n$ unless it is zero. This gives $p$ and (FC1), including $n=1$. All connected inner changes preserve ideals by [P2](annihilator.md#p2-the-actual-special-fibre), using determinant-one matrices as in [F4](blocks.md#f4-the-determinant-one-calculation).

Write $c=\prod_i\lambda_i$ for a chosen parameter with the specified invariant evaluation. Let $I$ be the greatest proper full-group stable ideal at this evaluation, as in [Z1](trace.md#z1-central-projection-and-the-correct-ideal). Let $I_+$ be the greatest proper ideal for the center with $p=c$, and $I_-$ the one with $p=-c$.

* If $c=0$, then $I_+=I_-$ is stable under the entire group by uniqueness and (FC1). Thus it lies in $I$, and maximality as a proper two-sided ideal gives equality.
* If $c\ne0$, then
$$
                       I=I_+\cap I_-,\qquad
               U/I\simeq U/I_+\ \times\ U/I_- .
 \tag{FC2}
$$
Indeed $p^2-c^2$ is an invariant character relation. In the quotient by all such relations $(1\pm p/c)/2$ are complementary central idempotents interchanged by a reflection. A proper stable ideal is proper in both factors because the reflection exchanges them. Its projection in each is contained in the corresponding greatest proper ideal. Conversely their intersection is stable and proper. This proves the first equality, and the idempotents give surjectivity in the second. In particular $I$ is the ideal of both central components together, without identifying the two in a determinant-one representation.

When a good part occurs in $D$ or $D^*$, its dual rows are odd and there are an even positive number of them since their sum is even. The neutral element then has a zero Cartan coordinate. Without a good part the positive dual size consists of paired even rows and $c\ne0$. This is exactly the very even distinction. Use just the scalar algebra in dimension zero.

## FC2. Evaluation on a flag component

In the positive entirely bad case use the complex flag of [FL1](flag-lift.md#fl1-the-algebra-and-the-normalization) with successive sizes $k_j$ of the half diagram, all even, ending in a maximal isotropic plane $E$. Its residual space is zero. There are two components exchanged by an isometry of determinant minus one. Fix one and use a paired basis whose first half spans its standard maximal plane and respects the flag. The normalized map from $U$ to the chart algebra on this component has the central evaluation with shifted list
$$
                           \coprod_j \rho_{k_j}
 \tag{FC3}
$$
in this basis. In particular the value of $p$ is nonzero. The opposite component has the other value of $p$ in the same original Cartan convention.

To check (FC3), at the chosen flag use the right ideal evaluation of FL2. After the antipode this is the left ideal with scalar $-\rho_{\mathfrak n}$ on the Levi. In the ordinary positive-root system of the flag, [PB1](mixed-pbw.md#pb1-the-central-scalar-on-a-parabolic-quotient) applies to any **central** word here, because a central word is invariant under the connected Levi and the ordered projection intertwines this action. Thus the negative half trace cancels in the shifted parameter, leaving just the strings of the trivial linear blocks. The ambient antipode preserves this evaluation. It fixes the even-degree symmetric trace words of Z4 and sends the symmetrized $p$ to $(-1)^n p$, with $n=\sum_j k_j$ even. These words generate by (FC1) and the degree induction of Z4. This proves the scalar assertion at the chosen flag and then on the component by determinant-one transport. Reflection interchanges the components and negates $p$. The half-neutral coordinates for the dual diagram have just these absolute values, since two rows of length $k_j$ give the opposite weight pairs of the string in (FC3). Thus both central extensions occur, with no choice left once the flag and the dual central evaluation are fixed.

## FC3. Which orbit is induced

The support of the PBW quotient by the kernel of the component map in FC2 is the closure of the induced component with maximal plane orientation $E$. Indeed the kernel is the antipode of the intersection over just this component by FL2. It is the same construction as [PJ1–PJ2](parabolic-core.md#pj1-a-left-ideal-at-each-flag) over the component, using its determinant-one frame charts and projective closedness. The latter follows also from the open and closed orientation criterion of F4. Explicitly the conjugated sections define a good filtration by the compatible-fraction bound of [PS3](projective-sections.md#ps3-a-bounded-list-of-presentations), the symbol of one has annihilator exactly the equations of the incidence image, and the PBW filtration has the same support. For the incidence at zero the sorted bad columns give the successive insertions of [F5](blocks.md#f5-support-on-the-selected-closure-and-the-individual-ranks). At each step the maximal lifts are dense and have the orientation given by inverse image of the shortened half-plane. Hence the entire incidence projects to this one closure. Grouping the steps into a single linear factor with transpose orbit gives the same image, by [LA2–LA3](levi.md#la2-a-linear-flag-with-a-specified-list-of-dimensions). One can see the equality by refining the prescribed maximal plane by the linear kernel flag and conversely forgetting the subflag.

The kernel is a proper two-sided ideal over its central extension, so the corresponding $I_+$ or $I_-$ contains it. Therefore the PBW variety of that greatest ideal lies in the selected closure. By (FC2) and the intersection rule [P7i](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions) the union of the two greatest-ideal varieties is the full top closure of [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair). The two open tops are disjoint and neither closure contains a point of the other open top, by orientation on the fixed ranks in F4. Each greatest ideal must therefore have the entire selected closure as its variety. Local reducedness there follows by quotient from PB2 since the two supports agree near this open top. This identifies the orbit in the definition of $d_{BV}$ in Counting §2.3 with the component selected by (2.11), using the paper's definition by the maximal ideal itself.

In particular a simple for the specified central extension lifts by FL5 to a flag module supported on just the matching component. Indeed the other component has a different scalar for $p$ in (FL1), so restriction of the balanced tensor to it is zero. For the full orthogonal compact action both flag components must be kept, since they are exchanged. In $D^*$ the compact action is determinant one even in the JAMS convention, so a simple over the invariant ideal selects one of the two evaluations by the central idempotents. The real flag component is the one transverse to an $L$-eigenspace by [F5](blocks.md#f5-support-on-the-selected-closure-and-the-individual-ranks). This gives the precise orientation test to apply when bounding flag modules.

For [#641](https://github.com/jiajunma/unipotentrepn/issues/641) use `BMSZ.AC.FlagLift.central_split`, `flag_component` and `ideal_component`. Only the character splitting is needed in the presence of a good zero coordinate. At a very even top the two components and their orientation enter **before** any test for existence of real inducing data.
