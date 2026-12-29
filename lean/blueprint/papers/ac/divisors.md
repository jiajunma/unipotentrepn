# Which signed orbits can have boundary divisors

[AC companion](README.md) · [#447](https://github.com/jiajunma/unipotentrepn/issues/447) · [JAMS 5.2, 5.3 and the following remark](https://doi.org/10.1090/jams/1082) · [The good parameter map](identification.md) · [The orbit criterion](rigidity.md)

We prove Theorems 5.2–5.3 and hence 3.16 in **both quaternionic types** directly from the constructed cycles and the geometry of the signed slice. We also give a test in ordinary quasi-distinguished type that is sharp for the boundary condition (OR). It can be applied to just one orbit or to the entire signed fibre. We use no estimate for the size of the packet.

## OS1. The rank differences

Let $c_1,c_2,\ldots$ be the columns of a nilpotent shape, with zeros appended. Write $\epsilon=1$ in orthogonal type, $-1$ in symplectic type and
$$
      a_i=c_i-c_{i+1},\qquad b_i=-\epsilon(-1)^{i+1}.
$$
A length $i$ is called paired here if $b_i=1$, so that $a_i$ is required to be even over the complex numbers. In ordinary signed diagrams its two signs have equal multiplicity. For $b_i=-1$ the ordinary signs are unrestricted. In starred types **every** $a_i$ is even by the primitive form test of [M1](marks.md#m1-why-the-marks-classify-the-lines).

Let $c'$ be the shape of a point in the boundary of a given signed orbit $F$ of shape $c$. Write
$$
          w_0=0,\qquad w_i=\sum_{j=1}^i(c'_j-c_j)
             =\operatorname{rk} e^i-\operatorname{rk}(e')^i .
$$
These are nonnegative and eventually zero by the minor test, and $w_i=0$ when $c_{i+1}=0$. Some $w_i$ is positive, since the top signed orbits are open and closed among matrices of exact shape by B3. Write $\Delta$ for the difference of **full complex** orbit dimensions between the larger and the smaller orbit. Then
$$
       \Delta
        =\sum_{i\ge1}w_i(a_i+b_i)
                     +\tfrac12\sum_{i\ge1}(w_i-w_{i-1})^2.
 \tag{OS1}
$$
Indeed use [L2](order.md#l2-column-dimensions-with-the-papers-normalization) with $c'_i=c_i+w_i-w_{i-1}$ and shift the index of the linear terms. The orbit dimension difference in the compact slice is $\Delta/2$ by the tangent calculation of [OF1](half-trace.md#of1-equations-on-the-compact-slice) at each of the two points. That tangent calculation of the reduced orbit uses only the ambient complex orbit, so applies also to the smaller shape. There are only finitely many signed shapes. Consequently (OR) is equivalent to excluding $\Delta=2$ for every boundary point of $F$.

Suppose now the dual parameter is good and quasi-distinguished. There are no positive equal designated pairs. By the [column formula H2](histories.md#h2-checking-the-shapes) we have
$$
        i\text{ with }b_i=-1,\quad c_{i+1}>0
                              \quad\Longrightarrow\quad a_i\ge2 .
 \tag{OS2}
$$
Indeed for a positive strict pair $(u,v)$ the two columns are $(u-1,v+1)$ and start at a paired position. Between successive pairs the gap is at least two. The same holds after the initial column $r_1+1$ in orthogonal type and before a possible final singleton or the final pair $(u-1,1)$ in the even-row rule. There is no claim at the last positive column.

It follows that every $w_i>0$ has $a_i+b_i\ge1$. The sum of squares in (OS1) is at least two since the finite sequence leaves zero and returns to it. Thus $\Delta=2$ forces a unique index $i$ with $w_i=1$, every other $w_j=0$, and $a_i+b_i=1$. The change of columns is $c'_i=c_i+1$, $c'_{i+1}=c_{i+1}-1$. The multiplicities obey
$$
      a'_i=a_i+2,\quad
      a'_{i+1}=a_{i+1}-1,\quad
      a'_{i-1}=a_{i-1}-1\quad\text{if }i>1
$$
with all others unchanged. If $b_i=-1$ this violates the parity requirement at $i+1$. Therefore the only possibility is
$$
                b_i=1,\qquad c_i=c_{i+1}>0 .
 \tag{OS3}
$$
In starred type the decrement by one at $i+1$ is impossible even here. This proves (OR) on **every** signed orbit in the starred quasi-distinguished case.

## OS2. The precise ordinary test

Use normalized bottom signs in ordinary type. For a matrix $e$ let $D_j^\sigma$ be the dimension of the sign-$\sigma$ part of $\operatorname{im} e^j$, starting at $j=0$. The number of length-$l$ chains with bottom sign $\sigma$ is
$$
 A_l^\sigma=D_{l-1}^\sigma-D_l^{-\sigma}-D_l^\sigma+D_{l+1}^{-\sigma}.
$$
In fact the first difference counts such chains of length **at least** $l$, by dropping the bottom box and alternating the remaining signs. Subtract the next count. Each $D_j^\sigma$ can only drop in a degeneration since it is a matrix rank. For the unique unit drop of OS1 exactly one $D_i^\sigma$ decreases. Thus the proposed boundary point needs one chain of length $i+1$ and sign $\sigma$, and if $i>1$ one of length $i-1$ and sign $-\sigma$. These are replaced by a pair of length $i$, one of each sign.

Conversely these conditions suffice. Here is an actual graded degeneration, so the test does not require a closure order for signed diagrams. Take $E_j=\mathbf C[z]/z^j$ with form
$$
       B_j(z^a,z^b)=(-1)^a [a+b=j-1].
$$
Multiplication by $z$ is skew. On $E_i\otimes E_2$ with variables $z,u$ take the product form, the alternating grading with sign $\sigma$ on $z^{i-1}u$, and the matrix $T_t$ of multiplication by $z+t u$. The form symmetry is $(-1)^i=\epsilon$ by (OS3), and the grading multiplier is the required one since complementary degrees sum to $i$. For $t\ne0$ there is a chain on $1$ of length $i+1$ with bottom $i t z^{i-1}u$. It is nondegenerate by the nonzero leading pairing. Modulo the image of $T_t$ the algebra has dimension two if $i>1$ and one if $i=1$, by setting $u=-z/t$. Thus the orthogonal complement is a single chain of length $i-1$ when positive. Its bottom can be taken on the line spanned by $z^{i-1}-t z^{i-2}u$, of opposite sign. This vector is killed by $T_t$, pairs to zero with $1$ by degree, and hence with the entire longer chain by skewness. At $t=0$ the two $z$-chains have length $i$ and opposite signs. Take the orthogonal sum with the unchanged chains. The primitive classification [D1](signed.md#d1-the-sign-convention) identifies the resulting family for $t\ne0$ with the chosen orbit and at zero with the required boundary orbit.

We have proved an exact test for failure of (OR) on $F$. There must be an index satisfying (OS3) and a pair of available opposite signs as just specified, with the shorter chain omitted for $i=1$. The case $i=1$ is a rank-one drop in a two-plane. In particular the ordinary quasi-distinguished case with **strictly decreasing positive BV columns** always passes (OR). The test is more general, because the two required signs need not both occur.

## OS3. Exhaustion in the stated ranges

Fix the real form throughout. The case of a starred good parameter that is not quasi-distinguished was settled in [HC4](identification.md#hc4-unconditional-tests-for-arbitrary-members). Its signed fibre, packet and label set are empty. Now take any good quasi-distinguished parameter.

Let $X$ be an arbitrary member of (2.2). Its compact-finite module is simple by [AS3](smooth.md#as3-closures-subquotients-and-the-graph) and has some top coefficient by HC4. Each such coefficient is a sum of admissible lines by OF4. If one occurs on an orbit $F$ passing (OR), [OR4](rigidity.md#or4-simplicity-and-uniqueness) shows that this is the whole AC, with multiplicity one. By [HC3](identification.md#hc3-membership-and-separation) and the good quasi-distinguished bijection of [4.11](../../../CombUnipotent/Homogeneous/Proposition411.lean), exactly one label has this line as its predicted cycle. Its constructed smooth class is simple, belongs to the same packet and has precisely this cycle. OR4 identifies the two compact-finite modules. [AS6](smooth.md#as6-from-a-polynomial-estimate-to-closed-image) then identifies the two smooth classes.

Thus if **every** signed orbit passes the test, the constructed map is surjective, including when the signed fibre is empty. It is injective by HC3. This proves 5.2, both assertions of 5.3 and the corresponding 3.16, with the determinant conventions of HC3. More locally it classifies all members meeting even one orbit passing the test, regardless of the other orbits.

By OS1 this applies to all quasi-distinguished $C^*,D^*$ parameters. By M1 there is at most one line on each such orbit. To see existence directly, at each of the successive zero-excess steps take the shortened signed diagram of the chosen orbit. Its signature is legal because the shortened chains obey the partner parity rule. At the end take the seed line and use M2 in reverse order. In the zero-excess case no linear kernel remains and the vacuum corrections give admissibility on the entire target stabilizer. Thus the AC is a bijection also onto the **unmarked** signed fibre. Together with HC4 this proves the remark after 5.3 and exhaustion for every good quaternionic parameter, independently of the general Counting inequality.

## OS4. Boundary checks

* In type $C$ with single dual row $2n+1$ the shape is zero. There is no index (OS3). The unique signed orbit has no boundary, in agreement with HC4.
* In type $M$ with dual row $2$, the columns are $1,1$. Either choice of bottom sign gives the boundary drop to zero. The two lines at a fixed nonzero signed orbit from the two polynomial parities in H6 are outside (OR).
* In type $D$ with dual rows $(5,3,1,1)$ the columns are $(6,2,2)$. The equality is at $i=2$. The available chains have lengths one and three, of multiplicities four and two. If all bottom signs are positive, the signature is $(8,2)$ and no opposite pair can be selected. Changing one bottom sign at length one supplies a degeneration with the same complex columns and the new signature $(7,3)$. The criterion concerns the chosen signed orbit. In the starred form the decrement at lengths one and three would give odd multiplicities.
* In type $C$ with dual rows $(1,1,1)$ one has a positive designated tie. The proof of (OS2) is only for quasi-distinguished input. In larger diagrams several such ties can be consecutive. For instance $(1,1,1,1,1)$ gives columns $(1,1,1,1)$ and a zero gap at the unpaired position $i=2$.

For [#447](https://github.com/jiajunma/unipotentrepn/issues/447) the proposed targets are `BMSZ.AC.OpenFibre.star_codimension`, `signed_divisor_criterion`, `quasi_bijection` and `quaternionic_exhaustion`. For ordinary diagrams with boundary divisors the section stabilization argument of OR2 needs a further analysis. The construction and its independent injectivity for those diagrams were proved in HC1–HC3.
