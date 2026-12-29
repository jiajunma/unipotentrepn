# An independent upper bound on the unitary packet

[AC companion](README.md) · [#408](https://github.com/jiajunma/unipotentrepn/issues/408) · [#419](https://github.com/jiajunma/unipotentrepn/issues/419) · [#417](https://github.com/jiajunma/unipotentrepn/issues/417) · [#418](https://github.com/jiajunma/unipotentrepn/issues/418) · [JAMS after Theorem 12.5](https://doi.org/10.1090/jams/1082) · [Counting v4 Theorems 7.5 and 7.7](https://arxiv.org/abs/2205.05266v4)

We prove that the single-line list in [AH6](hom.md#ah6-the-paintings-and-the-algebraic-histories) exhausts the **pair modules** for a good unitary parameter. No count, irreducible cell representation, classification of primitive ideals or wavefront comparison is needed. The same proof with two chains identifies the complex linear factor of (7.16). Only the elementary center identity and tensor invariant calculation of AH are used before obtaining the upper bound.

## AQ1. A chain with the required parity

Let $c=(c_1,\ldots,c_s)$ be a weakly decreasing list of positive integers of the same parity, of sum $N$. Put
$$
   n_i=\sum_{j>i} c_j\quad(0\le i\le s),\qquad
   \lambda=\coprod_{j=1}^s \rho_{c_j}.
$$
Use one chain in [X1](weyl-orbits.md#x1-the-two-spaces-of-arrows) with $V_0=V_+\oplus V_-$ of dimensions $(p,q)$ summing to $N$, and $\dim V_i=n_i$ for $1\le i<s$. Include a zero slot $V_s$ for formulas. Use the genuine cover exactly when $n_1$ is odd. This is the good unitary case since $N-n_1=c_1$. Alternatively take two independent chains with **the same** sizes $n_i$, sharing the unsplit $V_0$ of dimension $N$. This is the real group $\mathrm{GL}_N(\mathbf C)$ with parameter $(\lambda,\lambda)$, with no cover. The case of zero total dimension uses no chain and will be included at the end.

Use the Lie algebra $\mathfrak g$ at the outside, one copy of $\mathfrak{gl}(V_0)$ for each chain, and the compact complexification $K$ of the chosen pair in A1. Thus its matrix quotient $K^m$ acts on $V_0$ through the two diagonal blocks in the first case and the diagonal of the two copies of $\mathrm{GL}(V_0)$ in the second. Write $L=\prod_{i>0}\mathrm{GL}(V_i)$ for the internal groups, using all chains. Then $H=K^m\times L$ in X1. The full product of outside groups acts on $E$ by acting separately on the first arrow of its chain.

The conclusion for the unitary group is
$$
 \#\{\text{simple pair modules in the required sector killed by }I_\lambda\}
 \ \le\ \#\{\text{generator-signed diagrams of columns }c
                                      \text{ and signature }(p,q)\}.
 \tag{29}
$$
Take isomorphism classes on the left. For the complex linear group the right side is one, and the ideal is $I_{(\lambda,\lambda)}$. Use the greatest proper ideal over a scalar character as in [Z1](trace.md#z1-central-projection-and-the-correct-ideal). Only after AQ3 will we use the calculation of its variety in [AM2–AM3](type-a-minors.md#am2-the-symbol-equations).

## AQ2. The reduction is nonzero and has the right center

Take $\mathcal W=\mathcal W(E)$, with coordinate arrows $X_i$ and derivative symbols denoted by reverse arrows $Y_i$ using trace. For an infinitesimal action $D$ on $E$ put
$$
       \mu(D)=v(D)-\tfrac12\operatorname{tr}_E(D).
 \tag{30}
$$
This is the symmetrized differential from X3. It gives commuting Lie actions at different vertices and implements the ordinary differentiated conjugation by commutator on $\mathcal W$. On each individual arrow its two ends have precisely the form (14) under the substitution $z_{ia}\mapsto\partial_{ia},\ d_{ia}\mapsto -x_{ia}$. For instance the left matrix unit gives $-\sum_a x_{ja}\partial_{ia}-\frac12(\dim\text{ domain})\delta_{ij}$. The right one has the opposite convention. Thus the outside symbol is $-X_1Y_1$ and the internal symbol at $i$ is
$$
       Y_iX_i-X_{i+1}Y_{i+1},
 \tag{31}
$$
using zero after the last arrow.

Set
$$
  Q=\mathcal W/\mathcal W\mu(\mathfrak l),\qquad
  D=Q^L .
$$
The first quotient is by a **left** ideal. Invariants lift to invariant operators by compact averaging. Those operators commute with $\mu(\mathfrak l)$, hence preserve the left ideal by right multiplication. This gives a right $D$ action on $Q$ and an algebra structure on $D$ independent of lifts. Invariance under the matrix group agrees with invariance under its compact form on each finite span by A1. In particular $\mu$ at the outside gives an algebra map from $U(\mathfrak g)$ into $D$.

Here is a direct test that $1$ survives in $Q$. On one chain take a nonzero maximal minor $p_i$ of $X_1\cdots X_i$ using all $n_i$ columns. For instance take the first $n_i$ rows and test on the standard inclusions. Under the action on **functions** it transforms under $L$ by $\det h_i$, since all earlier changes cancel. The trace of the infinitesimal action at vertex $i$ on $E$ is $(n_{i+1}-n_{i-1})\operatorname{tr}$. Its coefficient is even because $n_{i-1}-n_{i+1}=c_i+c_{i+1}$. Thus the rational function
$$
        \prod_{i=1}^{s-1} p_i^{(n_{i+1}-n_{i-1})/2}
 \tag{32}
$$
is nonzero and killed by (30) at all internal vertices. For two chains multiply the two functions. The Weyl algebra acts on the rational function field, so the left ideal is proper. This proof of nonvanishing does not use an oscillator history.

For a central word $c_f$ of the first outside factor use [AH5](hom.md#ah5-the-exact-central-parameter) on the first arrow with the substitution just made. In $\mathcal W$ its value equals that of the incoming right action at vertex 1 on the central polynomial $u\mapsto f(-u,\rho_{c_1})$. At an internal vertex denote the incoming right and outgoing left actions by $R_i,L_{i+1}$. They commute. On the class of one in $Q$,
$$
     R_i(w)[1]=L_{i+1}(S(w))[1],\qquad w\in U(\mathfrak{gl}(V_i)),
 \tag{33}
$$
where $S$ is the antipode. Indeed the relation is $(R_i(B)+L_{i+1}(B))[1]=0$ on letters. Commute the moved rightmost letter past the remaining incoming actions and repeat. The antipode negates the evaluation parameter by A5, cancelling the minus in the preceding central polynomial. Iterate to the zero arrow, where the action is trivial and the evaluation parameter is $\rho_{c_s}$. Thus the central element maps to $f(\lambda)1$ in $D$. For two chains the computation applies to each. In particular the kernel of the outside algebra map is proper over the desired character and is **contained** in the greatest ideal. This direction of containment is sufficient.

## AQ3. Surjectivity by path contractions

Give the Weyl algebra Bernstein degree one on each letter, $Q$ the quotient filtration and $D$ the induced filtration. Its graded algebra is $(\operatorname{gr}Q)^L$ by averaging. The graded quotient of the polynomial ring defining $\operatorname{gr}Q$ is killed by the entries of (31). There may be further graded relations. We require only this inclusion of ideals.

By [AH2](hom.md#ah2-polynomial-invariants-and-the-filtered-upper-bound) an invariant homogeneous polynomial in the arrows and their reverses is a sum of contractions at every internal vertex. More explicitly lift from the symmetric powers to tensor powers, averaging the lift, and pair each incoming index with an outgoing index. Endpoints at the external vertex are free indices. Thus each term is a product of entries of directed paths from the outside back to the outside and traces of closed paths at internal vertices. A path meeting the outside partway can be cut there. For two chains invariants are taken separately at every internal vertex, so paths never need to pass through the outside from one chain to the other.

In the commutative quotient by (31) an inside-to-outside-to-inside turn at depth $i>0$ has matrix $Y_iX_i$. Replace it by $X_{i+1}Y_{i+1}$ or zero, so it turns at a **greater** depth. The sum of depths of the visited vertices increases with length fixed. Therefore the procedure terminates. An internal closed path must vanish, since a vertex of minimum depth gives such a turn, using cyclic rotation under the trace. If that minimum is zero cut the path there instead. A path with outside endpoints becomes a single trip to depth $j$ and back. The entries of its matrix are those of
$$
   X_1\cdots X_jY_j\cdots Y_1=(X_1Y_1)^j ,
 \tag{34}
$$
by the same replacements, starting with $j$ copies of the length-two trip. This calculation is on matrices with commuting coefficients, so associativity justifies every replacement. The terminal zero arrow also treats paths of excessive length.

It follows that $\operatorname{gr}D$ is generated by the symbols of the outside Lie letters, all of degree two. In detail an invariant class has an invariant polynomial representative by averaging on each finite degree. Its contractions reduce to the indicated polynomials. Leading products in $D$ give exactly these classes because right multiplication by the invariant lifts defines the multiplication. Subtract their lifts in the enveloping algebra to lower degree and continue. We have proved a filtered surjection
$$
       U(\mathfrak g)\ \longrightarrow\ D
 \tag{35}
$$
using twice the PBW degree. In particular every simple pair module counted in (29) is a $D$-module, by the final containment of AQ2.

We also need the module version. If $T$ is a finite rationally equivariant graded module over the polynomial ring of arrows and reverse arrows, killed by (31), then $T^L$ is finite over the polynomial ring in the outside symbols. Choose a finite $L$-stable homogeneous generating span. The polynomial tensor of that span surjects onto $T$. Average to lift invariants, and use the finite-generation argument of AH2 for the auxiliary span. Invariant scalar coefficients act through the polynomial reductions (34). This proves the assertion, with the natural grading.

## AQ4. Lifting a simple module and recovering it

Let $M$ be counted in AQ1. Form
$$
                     P=Q\otimes_D M .
 \tag{36}
$$
The action of $L$ comes from conjugation on operators in $Q$. The action of $K$ uses conjugation on $Q$ and the original action on $M$. These are well defined by (35) and pair covariance. They are locally rational by the finite spans of the representatives of any tensor. One has
$$
                P^L=[1]\otimes M\simeq M .
 \tag{37}
$$
Indeed the projection $Q\to Q^L=D$ by averaging is right $D$-linear. Its tensor is a projection onto $D\otimes_D M$ and equals averaging on $P$ by the pure tensor formula. This proves both injectivity and surjectivity in (37) without a flatness assumption. The outside action on (37) is the original one. The subspace generates $P$ over $\mathcal W$, and finite generation of $M$ over $U(\mathfrak g)$ gives finite generation of $P$ by (35).

For the moment write $\rho$ for the group action in (36). Its differential is $\mu$ on both compact and internal directions. In an internal direction the right term in $[\mu,a]$ vanishes in $Q$. In a compact direction it cancels against the action on the $M$ factor by balancing over $D$. To use X3 twist the group action by a character $\chi$ with differential $+\operatorname{tr}_E/2$, as follows.

* At internal vertex $i$ take $\det^{(n_{i+1}-n_{i-1})/2}$.
* At the split outside vertex take $(\det g_+\det g_-)^{n_1/2}$, using the determinant root on the cover when $n_1$ is odd.
* At the common outside vertex of two chains take $\det^{n_1}$.

These exponents follow by counting the copies of the domain dual and codomain in the arrows. The genuine deck sign in $M$ cancels when the root is used. Consequently the twisted action factors through $H$ and has differential $v$ exactly. Twisting has no effect on the Weyl module. In the following use the untwisted action for invariants and the twisted one for X1–X7. In particular the two kinds of invariants are not interchanged in (37).

All Weyl submodules of $P$ are stable for the twisted action by X3, hence for the original actions as well. A proper submodule has zero original $L$-invariants. Otherwise its intersection with (37) is a nonzero pair submodule, hence contains $M$ and generates $P$. The sum of all proper submodules is still proper since averaging an element in a finite sum averages each summand there. Let $N$ be the quotient by this sum. It is a simple Weyl module, with
$$
                    N^L\simeq M
 \tag{38}
$$
for the original action, by exactness of averaging. It is strongly equivariant after the fixed twist above. Any isomorphism between the resulting strong simples also intertwines the actions before twisting and the outside Weyl operators. Taking the original invariants recovers an isomorphism of pair modules. Thus the assignment is injective on isomorphism classes.

## AQ5. Both open rank tests occur

Give $N$ the Bernstein filtration from a finite generating span stable under both group actions. Its characteristic support satisfies (24). In particular it satisfies (31). At the outside the equations put $-X_1Y_1$ in the odd space in the split case. In the two-chain case the two outside matrices are negatives of one another by the equation for the diagonal compact algebra. We now prove that the characteristic support sees the required **top** power ranks.

Filter the original $N^L$ by intersecting with these levels. By averaging its graded space is $(\operatorname{gr}N)^L$. Its outside symbols act by the matrices above from (30), and the internal equations kill the graded module since the internal Lie actions preserve levels. The module argument of AQ3 gives finite generation over outside symbols of degree two. To obtain the usual PBW-good filtration on $M$ one may split the two parities of the Weyl filtration. Here are details of this conversion. Simultaneous dilation by $-1$ of the arrows is a central element of $L$, with value $(-1)^i$ at depth $i$ and identity at the outside. This element acts by $-1$ on every Weyl letter. Split a finite generating set into eigenvectors for it, for the original group action. Give a generator in the $+$ space degree zero and one in the $-$ space degree one, keeping their compact and internal spans. Now the sign on symbol degree $j$ is $(-1)^j$. This bounded shift has the same characteristic support. Only even graded levels have original $L$-invariants. Keep levels $2j$ and divide their indices by two. The resulting graded module on (38) is exactly the invariant module just described with degrees halved. It is finite over the ordinary PBW symbol ring, with finite-dimensional levels and compact covariance. Thus it computes the actual symbol support of $M$.

By AM3 and A6 a nonzero $M$ killed by the prescribed ideal has a symbol point of the exact outside shape. On two chains this means the prescribed shape in both factors. In detail the symbol bound follows by the annihilator upper equations. The dimension test in [AM4](type-a-minors.md#am4-detection-with-only-a-symbol-bound) forces a point of the full product orbit. Choose a product of lower minors certifying all the top power ranks there, one nonzero minor per positive rank in each outside matrix. Its substitution on the arrows cannot vanish on all of $\operatorname{Ch}N$. Otherwise some power of it kills $\operatorname{gr}N$ by the radical test, hence kills the invariant graded module too. This would contradict the chosen symbol point. If no rank is positive take the product one.

Thus some point of $\operatorname{Ch}N$ sees all those ranks. At any such point (34) implies that $X_1\cdots X_jY_j\cdots Y_1$ has rank $n_j$ for every $j$, since it factors through $V_j$. Hence all $X_j$ are injective and all $Y_j$ surjective. Conversely these two lists of conditions imply those ranks by injection of the successive forward products and surjection of the reverse products. The power at $j=s$ is zero by the terminal equation. This proves the exact equivalence on (24).

By [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange), applied to the twisted module, the forward and reverse open tests hold simultaneously at a point on the conormal closure of the dense support orbit of $N$. This conclusion does not follow just from a point on an unspecified component of $\operatorname{Ch}N$. The projection to the dense support orbit on both sides of the exchange is why X7 was needed.

## AQ6. One orbit per signed product

On the open part of (24) where the two tests hold put $x=-X_1Y_1$. In the split case it is odd of columns $c$ by AQ5. Let $P_j=X_1\cdots X_j$ and $P_0=1$. The maps $P_j$ identify $V_j$ with $\operatorname{im}x^j$ by (34). In these identifications the forward arrows are inclusions and the reverse arrows are $-x$ on the preceding image. Indeed
$$
                 P_jY_j=-x P_{j-1}
$$
follows successively from (31). Thus the entire pair of lists is unique up to the internal changes of basis once $x$ is given. Conversely take the spaces $\operatorname{im}x^j$, inclusions and $-x$. They satisfy (31), the compact equation and both open tests. In the case of two chains perform this twice for $x,-x$.

It follows that the indicated open of (24) consists of finitely many $H$-orbits indexed by the signed products in the split case, and one orbit in the two-chain case. To see the upper bound on **components**, each component meeting this open is an irreducible closure with a dense open covered by these finitely many orbits. It is $H$-stable by its conormal description. Hence one of the orbits it contains is dense there, by taking the union of their closures. Distinct components cannot use the same dense orbit. A simple module counted in (29) gives one such component by AQ4–AQ5, with distinct modules giving distinct components by X5. This proves (29) and the two-chain upper bound.

For a single column there are no nonzero arrows. The outside character is $\rho_N$, the support is zero, and the sole compatible signature label consists of the prescribed counts at length one. The construction gives the constant module with trivial outside Lie action. At $N=0$ the required sector selects one line in each of the two possible groups, exactly the two seeds. At two columns the internal equation is simply $Y_1X_1=0$. A full pair identifies the internal space with the image of $x$, as the formula predicts.

## AQ7. Consequences on the algebraic side

Now use the lower constructions.

1. For the good unitary pair AH6 gives one simple module per diagram on the right of (29), with the corresponding unique admissible line as its entire top cycle. The upper bound proves exhaustion. Thus the AC bijection in the remark on p. 92 holds at the level of pair modules, including the empty packet. The rank vector is a single one at the specified diagram in the generator convention.
2. For a complex linear group viewed as real, when $c$ is of one parity, [AI6](type-induction.md#ai6-characters-in-counting-and-examples) realizes the unique simple module by normalized scalar induction. This applies to all the bad rows taken once in Counting (7.16), since these have one parity. Thus the linear factor used there has rank one and trivial compact stabilizer character. Combining with the first conclusion supplies both input ACs for AI1–AI6. Distinct good inputs have disjoint signed supports in the induction. No assertion that a real wavefront set has a single orbit in mixed parity is used.
3. The independent upper bound works for arbitrary pair modules in the stated sector and ideal, without first matching them with a unitary globalization. The comparison of smooth classes and the nonzero smooth construction in [#410](https://github.com/jiajunma/unipotentrepn/issues/410) and [#411](https://github.com/jiajunma/unipotentrepn/issues/411) are still needed to pass to the precise smooth statement of JAMS.

The parity condition has two uses. In (32) and in the character of AQ4 it makes the internal exponents integral. At the outside the remaining half determinant is precisely the allowed cover. Applying the same proof unchanged across a transition of parity would already fail at the corresponding internal character. [UR1–UR6](ordered-chain.md) keep the resulting deck bit and prove the two rank tests even in the order putting all good heights first. For the mixed count see [UE4](bad-unitary.md#ue4-reassembly). For [#419](https://github.com/jiajunma/unipotentrepn/issues/419) the intended declarations are `BMSZ.AC.TypeA.Chain.quantum_reduction`, `lift_simple` and `full_rank_test`. The filtered surjection in AQ3 requires only the leading moment relations, so a complete presentation of their ideal is unnecessary. For [#408](https://github.com/jiajunma/unipotentrepn/issues/408) use `BMSZ.AC.TypeA.unitary_packet_bound` for the cardinal inequality and combine it with the actual lower construction only in the last step.
