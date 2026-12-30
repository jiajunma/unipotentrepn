# A half-dimension bound with a triangular factor

[AC companion](README.md) · [#649](https://github.com/jiajunma/unipotentrepn/issues/649) · [#15](https://github.com/jiajunma/unipotentrepn/issues/15) · [Counting v4 2.20 and §9](https://arxiv.org/abs/2205.05266v4) · [The ordinary detection test](detection.md) · [Flag stabilizers](flag-orbits.md)

Take a symmetric or alternating complex space $V$ of dimension $D$, symmetry $\epsilon=1$ or $-1$. Let $G$ be its full isometry group and $\mathfrak g$ the skew algebra. Let $W\subset V$ be isotropic with a complete flag, allowing $W=0$. Put $Z=W^\perp/W$, with a grading as in [C1](compact.md#c1-the-actual-groups). Write $\mathfrak h$ for the sum of the radical of the parabolic for $W$, the upper triangular algebra in $\mathfrak{gl}(W)$ preserving the flag and the compact-complex algebra on $Z$. Use trace to take its perpendicular. We prove
$$
          \dim(\mathcal O\cap\mathfrak h^\perp)
                        \ \le\ \tfrac12\dim\mathcal O
 \tag{PH}
$$
for every nilpotent orbit. Only nonempty intersections need be tested. This replaces the finite-orbit compact calculation when a flag is held fixed.

## PH1. Lines at a fixed matrix

Let $x$ be nilpotent skew with column lengths $c_j$, $o$ odd rows and Lie centralizer dimension
$$
                z(x)=\tfrac12\left(\sum_j c_j^2-\epsilon o\right)
$$
as in [L2](order.md#l2-column-dimensions-with-the-papers-normalization). For an isotropic line $\ell\subset\ker x$ let $y$ act on $\ell^\perp/\ell$. Given the two shapes, we need the following bound on the dimension of the space of choices of the line.
$$
              p\ \le\ \frac{z(x)-z(y)-1}{2}.
 \tag{PH1}
$$
For clarity we prove it on each of a finite list of strata.

Let $d$ be the largest positive integer with $\ell\subset \operatorname{im}x^{d-1}$. The possible lines lie in the $c_d$-dimensional space of bottoms of chains of length at least $d$, outside the subspace of bottoms of longer ones. The leading vector in the length-$d$ primitive space is nonzero. It has form of symmetry $\epsilon(-1)^{d-1}$ by [G1](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces). Call its self-pairing $a$, up to a nonzero square. For $d=1$ necessarily $a=0$ by isotropy.

Here is the rank test. For every $r\ge0$ passing from $x^r$ to the restriction to $\ell^\perp$ loses one in rank exactly if $\ell\subset\operatorname{im}x^r$, by taking the adjoint. Passing to the quotient loses another one exactly if $\ell\subset x^r\ell^\perp$. The second condition holds for $r<d-1$ since a preimage can then be taken in $\operatorname{im} x\subset\ell^\perp$. At $r=d-1$ choose a preimage of a generator. Its pairing with that generator is independent of the choice by skewness and is $a$ up to a fixed nonzero scalar. Indeed the longer-chain terms of the preimage are in $\operatorname{im} x$ and the length-$d$ terms give precisely the primitive form. For larger $r$ neither loss occurs.

* If $a\ne0$, one chain of length $d\ge2$ is shortened by two. The columns $c_{d-1}$ and $c_d$ each lose one, and $o$ stays fixed. The line dimension is at most $c_d-1$. The difference $z(x)-z(y)=c_{d-1}+c_d-1$ proves (PH1).
* If $a=0$, two chains of length $d$ are shortened by one, deleting both if $d=1$. The column $c_d$ loses two, and $o(x)-o(y)=2(-1)^{d-1}$. Thus
$$
     z(x)-z(y)=2c_d-2-\epsilon(-1)^{d-1}.
$$
For an alternating primitive form all lines pass the self-pairing test, giving at most $c_d-1$. For a symmetric primitive form the nonzero leading vector satisfies a nontrivial homogeneous quadratic equation, giving at most $c_d-2$. On a projective pivot chart this follows by the polynomial dependence on the remaining coordinates. The equation cannot vanish identically on such a chart since its homogeneous polynomial is nonzero. Both bounds give (PH1).

This includes the isotropic line in an orthogonal plane, the line in a symplectic plane, and both zero-dimensional quotients.

## PH2. One line at a time

The variety of isotropic lines has dimension
$$
                 b=D-1-\frac{1+\epsilon}{2}.
$$
In alternating type take every line and in symmetric type use the single smooth quadric. The latter has affine graph charts by choosing a dual isotropic vector and solving for its coefficient. Both varieties are transitive under the full group with local matrix transporters by completing a paired frame as in FO1. Also
$$
                 \dim G-\dim G(\ell^\perp/\ell)=2b+1
$$
by the count of skew letters. For orbits $O,O'$ of $x,y$ formula (PH1) therefore reads
$$
                  p\ \le\ b+\tfrac12(\dim O'-\dim O).
 \tag{PH2}
$$

To prove (PH) induct on $\dim W$. For zero this is the compact-complex slice calculation [D1](signed.md#d1-the-sign-convention) and [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum). Otherwise let $\ell$ be the first line of the fixed flag. Orthogonality to its positive radical and the line torus is exactly $x\ell=0$, by pairing the opposite blocks and the two line entries. The rest is precisely the analogous perpendicular condition for $y$ at the shorter flag in $\ell^\perp/\ell$. Indeed the radical for $W$ and upper triangular letters on $W$ together contain the entire line radical, and their projection modulo it and the line letter gives the stated shorter algebra.

First let the line vary with $x\in O$, fixing the shape $O'$ below. The incidence of such pairs has dimension at most $\dim O+p$. Fixing the line subtracts $b$, by the transitive line charts. With line fixed, projection to $O'$ has isomorphic fibres under the full residual group, and the shorter intersection has dimension at most $\dim O'/2$ by induction. Hence imposing it gives dimension at most
$$
                \dim O+p-b-\tfrac12\dim O'
                    \ \le\ \tfrac12\dim O .
$$
There are finitely many lower shapes. This proves (PH).

For detail on this dimension argument, take dimensions on irreducible pieces as transcendence degrees, taking the maximum over a finite union. At the generic matrix the line contributes at most the number of free parameters in PH1, also over an algebraic closure of the field of that matrix. Over a base with transporters the dimension of the whole incidence is the dimension of the base plus the maximum fibre dimension, with the same formula after restriction of the base. One can trivialize on the indicated charts after adjoining roots of units. An algebraic scalar extension on those charts costs zero transcendence degree and the inverse product coordinates give both bounds. For $O'$ pick the chain frames of G1 by constant-rank pivots, normalize the primitive forms and lift the chains with the orthogonal corrections there. These give the required transporters. The same estimates are upper bounds on either determinant-one component by inclusion. Thus no irreducibility assumption on an orthogonal line space or on a full orbit is used.

## PH3. Detection for a relative module

Let $\mathcal O$ be the full mixed BV top for an allowed parameter $\lambda$, including a good or an entirely bad parameter. Let $M$ be a nonzero finitely generated module over the enveloping algebra with this **invariant** central action and symbol support in $\overline{\mathcal O}$. Suppose that the restriction to $\mathfrak h$ is locally finite. It is enough for each vector to lie in a finite-dimensional stable subspace. Larger acting groups, finite sheets and scalar shifts of the letters of $\mathfrak h$ are allowed. Here and below a finite module over an algebra means a finitely generated one.

Choose a finite $\mathfrak h$-stable generating span and use the word filtration from it. The graded module is killed by the linear symbols of $\mathfrak h$ since these letters preserve levels, by commuting through the words. If its support misses the top, all finitely many full orbits met have dimension strictly smaller than $\dim\mathcal O$, by [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum). By (PH) the support then has dimension $a$ with $2a<\dim\mathcal O$. The word-count inequality of [P6](annihilator.md#p6-growth-for-a-module-of-the-pair) gives
$$
           \dim V(\operatorname{gr}\operatorname{Ann} M)
                      \ \le\ 2a ,
$$
contradicting the lower bound at $\lambda$ of [N1](detection.md#n1-the-two-estimates). This proves detection for the given filtration and for any good filtration by [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules). Each nonzero subquotient satisfies the same test. In particular passing to a simple quotient of a finite module does not remove its entire top.

One instance will be a finite module of global sections of a simple relative flag module. On the earlier flag the image of the stabilizer in $G(V_0)$ in (FO1) contains the radical of the parabolic of $W$ and a triangular group on $W$ by the extensions used in [FO3](flag-orbits.md#fo3-a-single-primitive-line-excludes-the-excess-radical), lifting all upper triangular blocks by the matching action on the filtered complement in $E$. It contains the compact group on $Z$, with the determinant condition of FO4. For the group acting on the sections, the derivative after normal division is the residual Lie action plus the scalar terms of (FO2). Thus the required Lie action is locally finite whenever the sections have the transported algebraic stabilizer action. This explains the need to include the triangular factor even when the original compact group is connected.

For [#649](https://github.com/jiajunma/unipotentrepn/issues/649) use `BMSZ.AC.FlagLift.line_dimension`, `triangular_half` and `residual_detection`. The dimension calculation concerns arbitrary nilpotent orbits. Only PH3 uses the half-neutral central parameter.
