# The real general linear packet and the Levi signs

[AC companion](README.md) · [#615](https://github.com/jiajunma/unipotentrepn/issues/615) · [#9](https://github.com/jiajunma/unipotentrepn/issues/9) · [#15](https://github.com/jiajunma/unipotentrepn/issues/15) · [Counting v4 §§2.4, 2.7, 7.2 and 9](https://arxiv.org/abs/2205.05266v4) · [Quaternionic and complex factors](linear-rigidity.md)

Write $c_1\ge\cdots\ge c_s>0$ for the dual rows, $\sum c_j=N$, $c_{s+1}=0$ and $\lambda=\coprod_j\rho_{c_j}$. Use the greatest proper ideal $I_\lambda$ of [AM1](type-a-minors.md#am1-a-strict-quotient-in-doubled-word-degree). A real painting of the transpose labels some of its columns by $d$ at the bottom. Write $\epsilon_j=1$ for these columns and $0$ otherwise. Put
$$
   X_\epsilon=
   \operatorname{Ind}^{\mathrm{GL}_N(\mathbf R)}_{P(c)}
       \left(\boxtimes_j(\operatorname{sgn}\det)^{\epsilon_j}\right)
$$
in normalized smooth induction, with $P(c)$ the standard flag parabolic in (2.4). We prove the following conclusions together.

* These representations, one per painting, are all the irreducibles at $I_\lambda$, without repetitions. They are unitarizable.
* Their top associated cycle consists of one compact-complex orbit of columns $c$ with multiplicity one. On its chain spaces of lengths $j$ and multiplicities $d_j=c_j-c_{j+1}$ the line is
$$
    (h_j)_j\ \longmapsto\
      \prod_{j:d_j>0} \det(h_j)^{\epsilon_1+\cdots+\epsilon_j},
       \qquad h_j\in\mathrm O_{d_j} .
 \tag{RL}
$$
The full class uses the retraction of [AI1](type-induction.md#ai1-the-formula-on-rows). On the genuine linear factor in §2.7 multiply this character by the sheet in (2.15) evaluated on the total stabilizer element.

## RL1. Matching bounds on pair modules

Use two orders for two purposes. To bound the number of arbitrary simple pair modules killed by the ideal, reorder the dual rows into the two parity lists of [RO2](real-flags.md#ro2-a-simple-on-the-ordered-chain-and-two-open-tests). Both the union of strings and the transpose shape are unchanged as multisets of strings or columns. By [RO3](real-flags.md#ro3-pairings-of-the-same-parity-and-the-bits) one has an injection into pairs of symmetric tables with bits. By [RO6](real-flags.md#ro6-inequalities-in-one-parity) each of the tables satisfies the hypotheses of [RW1](marked-walks.md#rw1-the-interval-of-a-defect). Therefore [RW4](marked-walks.md#rw4-a-factor-per-run) bounds the number of simples by
$$
                   \prod_{b>0}(1+\#\{j:c_j=b\}).
 \tag{RL1}
$$
This also covers a single list. At $N=0$ the upper bound one follows directly from the trivial pair.

Now use the **original decreasing order**. In each run of equal heights one can choose a suffix of any length for the $d$'s, with precisely one completion by dots and $c$'s, by [FT4](fine-types.md#ft4-recovering-the-sign-multiplicities). Thus the number of paintings equals (RL1), as in [the formal combinatorics](../../../CombUnipotent/CountingProof/AReal.lean). Each compact-finite induction has the indicated central character by [AI6](type-induction.md#ai6-characters-in-counting-and-examples). Its support bound and actual stabilizer action there give exactly (RL), by the primary decomposition in decreasing order. A scalar sign has rank one and zero differential and the chain of length $j$ uses exactly the first $j$ columns. The multiplicity space has dimension $d_j$ since the difference of consecutive column lengths counts such chains. By [AM4](type-a-minors.md#am4-detection-with-only-a-symbol-bound) every nonzero subquotient must meet the top. Additivity and rank one give simplicity and the annihilator test gives the required ideal. These arguments also apply to the empty flag using the scalar line.

By FT4 pair isomorphism recovers the number of signed blocks of each size and hence the painting. We now have as many distinct classes as the upper bound. This proves exhaustion. This last step uses no identification between an individual flag table and an inducing painting. In particular a bit in RO3 is a bit on a position orbit of a Weyl module. Formula (RL) concerns a nilpotent orbit of the associated graded pair module. The two may have different numbers of independent signs.

At $c=(1,1)$ the parameter is $(0,0)$. The paintings have zero, one or two signs, and (RL) gives respectively the trivial, determinant and trivial characters on $\mathrm O_1$. The three distinct compact tests are the exterior degrees zero, one and two. For the single sign, opposite odd weights on $\mathrm{SO}(2)$ are exchanged by the reflection in [FT3](fine-types.md#ft3-permuting-two-adjacent-lines). Keeping the full compact group in both the construction and the upper bound is essential.

## RL2. Smooth representations and Theorem 2.12

The smooth sections in RL1 have moderate growth by the norm and derivative argument of [LR2](linear-rigidity.md#lr2-the-actual-normalized-models) on real blocks. Each sign is locally constant, of modulus one, with no derivative contribution. Compact projection identifies the compact-finite part with the algebraic induction by [AI2](type-induction.md#ai2-the-parabolic-its-differential-and-the-family). By [AS3](smooth.md#as3-closures-subquotients-and-the-graph) simplicity passes to smooth irreducibility and the annihilator agrees. Conversely every smooth packet member in the paper category gives a simple pair module killed by $I_\lambda$. The pair identification of RL1 and its inverse extend by [AS6](smooth.md#as6-from-a-polynomial-estimate-to-closed-image). Thus the displayed map in Theorem 2.12 is bijective on the real form. The compact quotient integral of [LR3](linear-rigidity.md#lr3-the-invariant-form-on-a-normalized-flag) gives an invariant positive definite form and irreducibility on unitary completion.

Together with LR2 for the quaternionic form this proves the full Theorem 2.12 in the smooth category. For the quaternionic form the count is one if all the dual rows are even and zero otherwise. The single line there is trivial. The product count (7.8), the even-row test (7.9) and their factorization into the two parities agree with the cardinalities obtained here. The separate equality with a **multiplicity in coherent continuation** on the left of Proposition 7.4 requires a statement about that representation. It is nowhere used to deduce this packet classification.

## RL3. The actual sheet on a metaplectic Levi

In the Cartesian square (2.15) write
$$
   \widetilde G_b=\{(g,z): g\in\mathrm{GL}_N(\mathbf R),\
        z\in\mu_4,\ z^2=\operatorname{sgn}\det(g)\},
       \qquad \chi(g,z)=z .
$$
This character is genuine and locally constant. Tensoring the inflated representation by $\chi$ is an equivalence onto the genuine representations. In the inverse direction divide by $\chi$ and descend the now trivial deck action. The descent preserves smoothness and growth since the cover has local sections and finite fibres. Lie actions and hence the greatest-ideal condition are unchanged. In compact complex coordinates the character is $z$ on $z^2=\det(k)$, $k\in\mathrm O_N(\mathbf C)$. This is because the real compact determinant already has values in $\{1,-1\}$ and the same equation holds on both complex components.

Use the original good filtration tensored with this line. Its graded module and its local layers defining the cycle are just the original ones tensored with the restricted line. Thus (RL) acquires one factor $z$, with
$$
                   z^2=\prod_j\det(h_j)^j.
$$
Indeed $h_j$ acts on $j$ copies of its multiplicity space. The unipotent part has determinant one. In a refined block parabolic one uses the same **total** character. Pulling back to the product of block covers sends it to the product of their characters by multiplication of the roots, trivial on the kernel of that product. Tensoring induction gives this twist by multiplying a section at $g$ by $\chi(g)$, as follows directly from the covariance and right translation. This proves the Levi identification for §9, including the genuine line above the zero-dimensional group.

For [#615](https://github.com/jiajunma/unipotentrepn/issues/615) use `BMSZ.AC.RealLinear.packet_bound`, `painted_bijection`, `signed_cycle` and `smooth_realization`. The separate finite classification on the paper's chosen domain is in [AGeneralLinear](../../../CombUnipotent/CountingProof/AGeneralLinear.lean). The steps here supply a route to its representation identification and to the class on the actual stabilizer.
