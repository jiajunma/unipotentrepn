# The generic PBW ring of the maximal stable quotient

[AC companion](README.md) · [#444](https://github.com/jiajunma/unipotentrepn/issues/444) · [#399](https://github.com/jiajunma/unipotentrepn/issues/399) · [#327](https://github.com/jiajunma/unipotentrepn/issues/327) · [JAMS 4.6 and 5.3](https://doi.org/10.1090/jams/1082) · [The linear chain for comparison](quiver.md)

Fix a good parameter of any of the six types. Write $G$ for the full complex isometry group of the defining space, $\mathfrak g$ for its Lie algebra and $I_\lambda$ for the prescribed greatest proper stable ideal. Take the **ordinary PBW filtration** on $B=U(\mathfrak g)/I_\lambda$. With $\mathcal O$ the BV shape, we prove
$$
    \left.\operatorname{gr} B\right|_{\mathcal O}
                      =\mathcal O_{\mathcal O}.
 \tag{OC}
$$
Here the notation means that on a neighbourhood of the top in the ambient space the defining ideal equals the reduced ideal of $\overline{\mathcal O}$. In particular the equality retains all normal infinitesimal information. Merely tensoring the ring with the reduced orbit would give a much weaker assertion. We make no claim that the graded algebra is reduced everywhere.

For a proof that also gives the one-step strict maps use [SR1–SR5](single-reduction.md). The argument here gives a separate realization of the reduction with all matrix variables at once.

The method uses a finite chain of rectangular matrices. We first map the enveloping algebra onto a filtered algebra of invariants. Its *kernel is contained in* $I_\lambda$. A surjection from the classical chain then gives the required upper bound on the size of each local ring.

## OC1. The quantum equations and the side of the ideal

For dual rows $r_1,\ldots,r_l$ use the successive defining spaces $V_0,\ldots,V_l$ of [H2](histories.md#h2-checking-the-shapes) after $0,\ldots,l$ deletions. In the starred cases take the ordinary complex forms of the same dimensions throughout, even when the real starred descent would have no painting. In other words change $C^*,D^*$ to $C,D$ first. The alternating or symmetric forms of consecutive spaces have opposite symmetry. Write $G_i$ for their full isometry groups, $G_0=G$, and set
$$
   H=\prod_{i=1}^l G_i,\qquad
   E=\bigoplus_{i=1}^l\operatorname{Hom}(V_{i-1},V_i),\qquad
   \omega(u,v)=\sum_i\operatorname{tr}(u_i^*v_i).
$$
Use $\operatorname{tr}$ for the trace pairing at each vertex. The last space is zero or an orthogonal line, so its Lie algebra is zero. This includes the chain of length zero.

Let $\mathcal W$ be the Weyl algebra of $E$, with degrees of letters one. In [O1](oscillator.md#o1-the-algebra-on-which-to-compare-operators) take the symmetrized quadratic operator at each incident end and add at an internal vertex. These Lie maps $\mu_i$ commute between different vertices. For a variable $f\in E$ write
$$
        x_i=f_i^* f_i,\qquad y_i=f_i f_i^* .
$$
The two signs in (O1) apply in either order of the forms. Indeed for $Sf=D f-f A$ use $(Sf)^*=-f^*D+A f^*$. Thus the leading moment matrices are $x_1/2$ outside and $(x_{i+1}-y_i)/2$ inside, with $x_{l+1}=0$ at the last point. In length zero use zero for the outside symbol.

Use the **right** ideal and its quotient
$$
 J=\sum_{i>0}\mu_i(\mathfrak g_i)\mathcal W,\qquad
 R=\mathcal W/J,\qquad D=R^H .
$$
The quotient is filtered and is a right module. Invariants lift, with the same degree bound, to invariant operators by compact averaging in each filtered piece. Indeed the compact parts span the required invariant test, by the Lie algebra complexification and one compact point in each component. See [C2](compact.md) for the polynomial argument. An invariant operator commutes with the internal Lie maps and therefore preserves $J$ by left multiplication. This gives an algebra structure on $D$, with $\mu_0$ mapping $U(\mathfrak g)$ into it. Everything is equivariant for $G$, including its disconnected components.

The unit survives. Choose the nonzero algebraic iteration of [W2](witness.md#w2-construction-at-good-parity) for the ordinary complex dimensions and some ordinary signed realization. Its vector space is a quotient of the tensor of all polynomial oscillator models and a seed line, allowing any sign twists used in W2. The space before taking these quotients is a left $\mathcal W$-module by the independent actions of the Weyl factors. On a common vertex the diagonal Lie operator in the tensor is exactly $\mu_i$ by O1 and V4, after the indicated scalar normalization of the Weyl letters on each edge. All twists here have zero differential. The map to the final quotient kills the image of every such $\mu_i$. Indeed at the step removing vertex $i$ one imposes the diagonal Lie relations, and the other commuting actions pass through each earlier quotient. If $1=\sum\mu_i(Y_j)w_j$ with $w_j\in\mathcal W$, every vector would have zero image. This proves $1\ne0$ in $R$. We used only the existence part of W2, with its independent proof by K4.

## OC2. Central action and invariant generation

For a full invariant central element at the outside use [O3–O5](oscillator.md#o5-the-longer-parameter-and-deletion-of-one-row) on the first edge. The result is the incoming central operator at vertex $1$ with the character obtained by adjoining the prescribed tail when evaluating in the opposite direction. Write $A_i$ for the incoming and $B_i$ for the outgoing action at vertex $i$, using zero Lie action when there is no next edge. Acting from the right on the class of one gives
$$
                [A_i(u)]=[B_i(Su)]
$$
for every enveloping word $u$, where $S$ reverses the word and negates its letters. Start with the leftmost letter by the definition of the right ideal, commute its replacement past the remaining incoming operators and iterate. This identity at the class of one suffices for equality of the two invariant classes. The antipode fixes the full invariant centers by O3. Now iterate on the remaining edges. The terminal scalar is the evaluation at rank zero. O5 identifies the composite evaluation with $\chi_\lambda$ for the entire good partition. Hence
$$
              \ker(U(\mathfrak g)\to D)\ \subseteq\ I_\lambda
 \tag{OC2}
$$
by properness, equivariance and [Z1](trace.md#z1-central-projection-and-the-correct-ideal).

Here is a short tensor proof of the invariant calculation used next. The equivalent compact argument is available in the project in [the invariant and matrix chapters](../HOWE.md#compact-invariant-generation). On a complex orthogonal or symplectic space $V$ take the usual positive norm and the real or quaternionic conjugate-linear structure $J_V$. In the real case take a random real matrix $T$ with independent standard real normal coordinates. In the symplectic case take a quaternionic matrix with blocks
$$
        \begin{pmatrix} a& b\\-\bar b&\bar a\end{pmatrix},
$$
one block for each pair of quaternionic indices, with independent standard real normal real and imaginary parts for $a,b$. In both cases $T$ commutes with $J_V$. For $T=UP$ the ordinary polar decomposition has $P$ positive semidefinite and $U$ in the compact isometry group. For the singular case extend the isometry of the image of $P$ to its orthogonal complement using orthonormal bases or paired orthonormal bases. The positive square root commutes with $J_V$ by its real polynomial expression on the finite spectrum.

If $v$ in $V^{\otimes m}$ is invariant under the compact group, then
$$
       \langle v,T^{\otimes m}v\rangle
                    =\langle v,P^{\otimes m}v\rangle\ge0 .
$$
For $v\ne0$ the integral of this polynomial is positive, since it is positive in a ball about the identity. The operator $\mathbb E(T^{\otimes m})$ therefore has zero kernel on the invariant space. Its range is contained in the span of products of pair tensors. In fact, for the orthogonal model $\mathbb E(T_{ij}T_{kl})=\delta_{ik}\delta_{jl}$. In the symplectic model the covariance without conjugation is $2J_{ik}J_{jl}$, with $J$ block diagonal with blocks $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. This follows by multiplying the displayed entries, using $\mathbb E(a^2)=0$ and $\mathbb E(a\bar a)=2$. Each higher moment is the sum over pairings of products of the two-letter covariances. Integrating one real coordinate by parts gives $\mathbb E(t p(t))=\mathbb E(p'(t))$, and applying this to the first linear form times the remaining product proves the formula by induction. Only polynomial integrals are needed, all absolutely convergent. Each pair tensor is invariant under the full complex isometry group. By the injection and comparison of dimensions these products span all invariant tensors, including degree zero. Odd degrees have zero invariants. For dimension zero this follows directly.

Apply this proof independently at every internal vertex, identifying duals by the forms. For polynomial invariants lift symmetric powers to tensor powers by the average of permutations. Thus each invariant contraction is a product of entries of paths between two external indices and traces of closed internal paths. To see this, regard each arrow as an edge with one index at each end. Pair its internal indices according to the chosen contractions. Every internal index then belongs to a joining pair. Following from an unpaired external end gives a path to another such end, and the components left over are cycles. Reversing an arrow uses the adjoint and the change of form order may contribute a scalar sign. This proof uses the **full** orthogonal groups, so no extra volume tensors occur.

## OC3. The classical chain controls the PBW degrees

Put
$$
      C=\mathbf C[E]/(y_i-x_{i+1}:1\le i\le l).
$$
Take **all entries** of the indicated matrices. The trace pairing on each skew Lie algebra is nondegenerate by symmetric and skew projections, so these are exactly the equations from the leading internal operators. There is a graded surjection $C\twoheadrightarrow\operatorname{gr}R$, since the initial ideal contains those entries. Averaging in each degree gives
$$
             C^H\twoheadrightarrow(\operatorname{gr}R)^H
                                      =\operatorname{gr}D .
$$
These are algebra maps. The graded product agrees with the product on symbols of invariant lifts. This does not require that $R$ itself be an algebra.

In a path product, a backtrack $i\to i-1\to i$ at $i>0$ has matrix $y_i$. Replace it by $x_{i+1}$, or zero at the last vertex. This increases the sum of the visited depths, which is bounded at fixed length. Closed internal paths vanish by cyclic rotation to a backtrack through a minimum. Each external path is reduced to one trip out and back. Its matrix is
$$
              f_1^*\cdots f_j^* f_j\cdots f_1=x_1^j .
$$
Indeed use $x_i=y_{i-1}$ successively for $i>1$. Consequently the invariant ring $C^H$ is generated by entries of $x_1$ in degree two. This reasoning takes place in the ring with just the stated equations, before passing to any reduced locus. It works also with a zero edge.

Thus $\operatorname{gr}D$ is generated by leading quadratic symbols of the outside action. Its odd components vanish. In degree $2a$ subtract a degree-$a$ PBW word combination with the given symbol and continue at $2a-2$. This proves surjectivity of $U(\mathfrak g)\to D$, with the PBW filtration mapping onto the filtration at degrees $2a$. Now (OC2) yields filtered surjections
$$
                   U(\mathfrak g)\longrightarrow D\longrightarrow B
$$
strict for these paired degrees. In particular the original quotient PBW symbols receive a surjection from $C^H$ in which the coordinates of $\mathfrak g^*$ are the entries of $x_1/2$ in trace duality. This deduction is where strictness is needed.

## OC4. Smoothness just above the top

Fix $x_0\in\mathcal O$. Choose a product $q$ of nonzero-at-$x_0$ minors of its powers, one maximal required rank per positive power of positive rank. Here $q$ is the corresponding polynomial on the ambient skew matrices, and $q=1$ is allowed. Use the open $q(x_1/2)\ne0$ in the classical chain. We show that all its local rings at closed points are reduced by inspecting the original equations.

At the terminal vertex $y_l=0$. Read the equations from the end to the beginning. The [unpolarized calculation J1](regular.md#j1-rank-transport-on-points), with the step sizes of H2, bounds each $x_i$ by its target shape. The same calculation read from the beginning to the end shows that every one has the **exact** required shape on the chosen open. In fact the minors force equality at $x_1$, and $x_i$ at its top forces $y_i$ at the source top and $f_i$ to have nondegenerate image of codimension $d_i=0$ or $1$. This determines the shape of $x_{i+1}$. Multiplication of a nilpotent by $1/2$ preserves all ranks and its full orbit.

The differential of $f_i\mapsto y_i$ is onto $\mathfrak g_i$ at these points by [K1](strictness.md#k1-why-excess-one-is-allowed). In the codimension-one case the orthogonal complement is a **symmetric line**, whose skew algebra vanishes. Consequently the differential of the joint map $(y_i-x_{i+1})_i$ is onto $\bigoplus_{i>0}\mathfrak g_i$. Solve the linear equations starting at $i=l$ and moving backwards, since the variation of $x_{i+1}$ is then known. This also proves surjectivity for an empty codomain.

Take independent coordinates of all the equations and complete their independent linear parts to a basis. By [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection) formal substitution identifies the quotient of the power series ring by these equations with a power series ring in the remaining variables. The local ring injects into this completion by the same local separation argument. Thus it is reduced. A nonzero nilpotent in the localization of $C$ would survive at some maximal ideal by taking a maximal ideal containing its annihilator. This proves reducedness on the chosen open.

Every polynomial vanishing on $\overline{\mathcal O}$ therefore maps to zero in $C[q^{-1}]$ by the Nullstellensatz and the pointwise rank bound. The localization of the subring $C^H$ injects into this ring since the denominator is invariant. By OC3 those polynomials act by zero on $(\operatorname{gr}B)[q^{-1}]$. Conversely the ideal of the latter quotient vanishes on $\mathcal O\cap\{q\ne0\}$ by [W6](witness.md#w6-equality-including-both-components). This proves (OC) on the chosen open. Equivalently, in the graded polynomial algebra on $\mathfrak g^*$, for every polynomial $p$ in the reduced ideal of the closure,
$$
                   q^a p\ \in\ \operatorname{gr} I_\lambda
              \qquad\text{for some }a\ge0 .
 \tag{OC4}
$$
No assertion that reducedness passes to arbitrary quotients is used. The vanishing in $C[q^{-1}]$ and the known top support of the final quotient give the two separate inclusions.

## OC5. Checks for the port

* For a sole positive $M$ row of size $2r$, the last space is an orthogonal line, the internal moment has zero Lie algebra and $C$ is a polynomial ring. Its sign invariants are the even polynomials. The outside symbol at a nonzero point is a rank-one matrix, as in H6.
* For $M$ with dual rows $(2,2)$ the sizes are $4,3,0$. The equations include $f_1 f_1^*=0$. On the target top $f_1$ has rank two, so a proof requiring it to be onto would fail. Its image is nondegenerate by J1 and the skew algebra on the remaining line is zero, as required in OC4.
* For a very even shape use the full $G_0$ throughout. An initial full invariant character alone would not select the two signs of a Pfaffian separately. The proof uses the full stable ideal and the rank tests on both components.

For [#444](https://github.com/jiajunma/unipotentrepn/issues/444) take `BMSZ.AC.IsometryChain.reduction` for OC1–OC3 and `top_reduced` for OC4. Only the localized statement (OC4) is needed in [#445](https://github.com/jiajunma/unipotentrepn/issues/445). For a shorter formalization one can use the existing invariant calculation of [#61](https://github.com/jiajunma/unipotentrepn/issues/61) and [#62](https://github.com/jiajunma/unipotentrepn/issues/62) separately at each internal space. The explicit tensor proof above explains its range and which contractions must be kept.
