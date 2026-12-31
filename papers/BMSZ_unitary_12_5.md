# Tensor conventions for Construction §12.2, Theorem 12.5

Based on pages 90–92 of the [published JAMS version](https://doi.org/10.1090/jams/1082).
Fix the product Hermitian form, central character $t\mapsto e^t$ for $t\in i\mathbb R$ and ordinary action on page 91
$(g,h)(v\otimes w)=gv\otimes hw$. The interpretation of the “natural homomorphism” below is this action.
Page 91 does not give a matrix formula for this homomorphism. If the intention was for the second factor to act by $\bar h$ in a signature basis,
there is another formulation that preserves the original recursion, as shown in the comparison below.

The [JAMS correction sheet](BMSZ_JAMS_correction.pdf#page=4) specifies $g\otimes\bar h$ and retains the printed recursion. The [review](BMSZ_JAMS_review.pdf#page=10) gives the comparison, including the action on the cover.

## Minimal change with the ordinary tensor action

In the recursion preceding Theorem 12.5 on page 92, replace $\pi_{\tau'}$ by the smooth contragredient $\pi_{\tau'}^\vee$ only in the nonempty branch.

$$
\pi_\tau=(\omega_{\tau,\tau'}\widehat\otimes\pi_{\tau'}^\vee)_{G_{\tau'}}.
$$

Retain the two zero-dimensional initial values, PUP, Lemma 12.3 and the target statement of Theorem 12.5.
This issue is independent of the sign issue for $J,L$ in §4. Below we distinguish the counterexample to the original formula, the tests passed by this change and the representation-theoretic inputs required for a general proof.

## Three-box test

Take $U(2,1)$ with dual partition $(1,1,1)$. There is exactly one painting $\bullet\bullet r$,
which descends successively to $sr,r,\varnothing$. The successive groups are
$U(2,1),\widetilde U(1,1),U(1,0),\widetilde U(0,0)$.
For admissibility, uniqueness and descent, see [Example.lean](../lean/CombUnipotent/Fock/Example.lean).

Restrict the oscillator representations $X,Y$ used in two successive steps to the common $\widetilde U(1,1)$.
The product form on page 91 makes them arise from two positive and one negative copies of the standard space, and one positive and zero negative copies, respectively.
Interchanging the two factors of the second tensor product preserves the form. The original formula requires a continuous bilinear map invariant under the diagonal subgroup for these two actions.
In the combined polynomial model take three pairs of positive variables $x_i,y_i$ and one pair of negative variables $u,v$. Write $E_x=x\partial_x$.
Such a map annihilates the images of the following three operators.

$$
H_1=\sum E_{x_i}-E_u+1,\qquad
H_2=\sum E_{y_i}-E_v+1,\qquad
D=a\sum\partial_{x_i}\partial_{y_i}+buv,\quad b\ne0 .
$$

The operators are taken from [Funke–Hofmann, Appendix B, Lemma B.2](https://www.maths.dur.ac.uk/users/jens.funke/unisingular-last.pdf#page=42)
in the case $r=s=1$. Divide the first two formulas by $2i$. In the last formula one may take $a=-4\lambda,b=-1/\lambda$.
In both cases the difference between the positive and negative counts is one, so the two half-traces sum to one. The differential formulas and the density of polynomials in the smooth vectors are external inputs.

If a monomial lacks $u$ or $v$, the corresponding weight is strictly positive. Write each remaining monomial as $uvM$ and use $DM$ to reduce its value to those on
terms of lower degree in $u$, so the values on all monomials are zero.
Let $r_0,q$ be the quotient maps at the lower and upper steps, respectively. Fix any lower-level vector $z$,
and $(x,y)\mapsto q(x\otimes r_0(y\otimes z))$ is precisely such a map.
Continuity, density of the span of pure tensors and surjectivity of both maps imply that the final quotient is zero.
Thus on this input the original formula cannot take a value in the listed set of irreducible representations.

After switching to the smooth contragredient, the zero-dimensional characters cancel. The vacuum coefficient of circle weight zero detects the nonvanishing of the next quotient.
Upon further restriction to the common intermediate group, $X$ factors into $Y$ and a pair of mutually conjugate factors.
Contracting the latter pair gives a continuous equivariant surjection $B:X\to Y$. If the lower quotient $P$ is nonzero,
one can choose a lower-level vector $z$ such that
$(x,d)\mapsto\langle r_0(Bx\otimes z),d\rangle$ is nonzero on $X\times P^\vee$.
It is continuous and invariant, so the revised upper quotient is nonzero. This step additionally uses the orthogonal direct sum decomposition of the oscillator representation, the point-separating property of the smooth dual and the extension property of the completed projective tensor product.

The above dependencies are listed in [LocalAssumptions.lean](../lean/CombUnipotent/LocalAssumptions.lean) under the four entries
`unitaryTensors`, `unitaryDuals`, `unitaryJacobi`, `unitarySum`.
Among these, `unitaryFock` has already been derived from [Jacobi covariance and differentiation along real curves](../lean/CombUnipotent/Fock/CovariantRealization.lean)
. The dense polynomial model, the symplectic Lie algebra action and the compatibility of the actual group action with differentiation remain inputs.
The [comparison of the two recursions](../lean/CombUnipotent/Fock/Scope.lean) does not assume the nonvanishing of any lift.

## If the “natural homomorphism” uses the conjugate lower-level action

Take $\theta(h)=\bar h$ in a signature basis and on the determinant square-root cover take
$\theta(h,z)=(\bar h,\bar z)$. It fixes the kernel of the cover. Both [tensor actions](../lean/CombUnipotent/Fock/CovariantTensor.lean)
preserve the product form on page 91, so preservation of the form alone cannot distinguish them. In $U(1,1)$ take
$h=i\,1_2$. The second factors of the two actions are $i\,1_2$ and $-i\,1_2$, respectively, and switching sheets of the cover cannot change this difference.

For the lower-level representation $P$ actually occurring in the recursion, one needs an MVW isomorphism
$E:P\longrightarrow P^\vee$, a complex-linear topological isomorphism satisfying
$E P(h)=P^\vee(\theta h) E$. One can then specify the action of $g\otimes\bar h$ explicitly and retain the original recursion.
Indeed, $1\widehat\otimes E$ transforms the diagonal action under the conjugate convention into
$\omega(g,\theta h)\widehat\otimes P^\vee(\theta h)$.
Since $\theta$ is surjective, the closed subspace of relations generated as $h$ ranges over the smaller group is exactly the closed subspace of relations for the ordinary action paired with the smooth contragredient.
Thus the two Hausdorff quotients are equivariantly isomorphic, and induction over the steps gives the same recursive result. See
[closed relations and tensor extension](../lean/CombUnipotent/Fock/CovariantTransfer.lean)
and the [comparison for all paintings](../lean/CombUnipotent/Fock/CovariantConvention.lean).
The only additional result needed here is the MVW theorem for ordinary unitary groups. For a genuine representation, first twist away the phase character so that the representation descends to the ordinary group.
Since the phase is inverted under $\theta$, pulling back the isomorphism for the ordinary group gives the required isomorphism. Lean has checked
[descent and duality](../lean/CombUnipotent/Fock/OppositionDual.lean) and
[Theorem 12.5 under this convention](../lean/CombUnipotent/Fock/OppositionCount.lean).
The three-box counterexample for the ordinary tensor action does not use MVW.

## Computation for general signed diagrams

Denote the two antilinear contractions by $A,B$ and the operators at the two ends by $T=AB,N=BA$.
By the [trace formula](../lean/CombUnipotent/Unitary/MomentTrace.lean), the two moment maps have the same sign under the ordinary tensor action.
If the column lengths at the larger end are $(a,x)$ and the dimension at the smaller end is $\sum x_i$, then $B$ is surjective and
$Q(T^{j+1}u,v)=R(Bv,N^j Bu)$. Thus the diagram read off at $N$ is obtained by deleting exactly one column.
Reading off the diagram at $-N$ requires precisely the interchange of the positive and negative multiplicities for each even row length.
The [reverse construction](../lean/CombUnipotent/Unitary/IncidenceCriterion.lean) has also been verified.
For the distinction between the oscillator convention and the direction of column deletion, see [Trapa, Remark 2.4 and Conjecture 2.5](https://www.math.utah.edu/~ptrapa/dub10.pdf#page=11).

Under the revised convention, each admissible painting corresponds to a unique path of signed diagrams satisfying the moment map relation at each step, giving the bijection in Counting.
Under the original convention, interchange the two entries of the power form at depths congruent to two or three modulo four.
The [exact criterion](../lean/CombUnipotent/Unitary/TowerDefect.lean) specifies when a path exists.
For example, no rectangular diagram with row length at least three and unequal multiplicities of the two signs has such a path.
The calculations so far concern orbits. The three-box example has the independent Fock proof above. We now explain how to determine from the path whether the quotient vanishes in the general case.

## From matrices to smooth quotients

On a fixed Hermitian space, the [classification up to conjugacy](../lean/CombUnipotent/Unitary/NilpotentClass.lean)
gives an isometric isomorphism intertwining two self-adjoint nilpotent operators with the same signed diagram.
Thus two adjacent steps can use [the same matrix](../lean/CombUnipotent/Unitary/MatrixPath.lean) in the intermediate group.
Let $Q,R$ be the forms at the larger and smaller ends, respectively, linear in the first variable. Take conjugation $j$ in a signature basis at the smaller end,
and in the Hom model use the form $-iQ$ at the larger end and $R$ at the smaller end. Set $F=Aj$. Then $F^*=ijB$ and

$$
FF^*=iT,\qquad F^*F=j(-iN)j,\qquad
\operatorname{tr}_{\mathbb R}(F_z^* F_w)=2\operatorname{Im}_{\mathbb R}(Q\otimes R)(z,w).
$$

Here the imaginary part is taken as a real coordinate. The half-trace in the Heisenberg group law thus gives exactly the central term on page 91.
The action of the smaller group is transported to the Hom model via $h\mapsto jhj$. See
[coordinates](../lean/CombUnipotent/Unitary/HomCoordinates.lean),
[real trace](../lean/CombUnipotent/Unitary/RealTrace.lean),
[equivariance](../lean/CombUnipotent/Unitary/HomEquivalence.lean) and
[the full-rank criterion](../lean/CombUnipotent/Unitary/MaximalIff.lean).

Denote by $Y$ the representation of the smaller group actually used as a tensor factor. In isotypic quotient notation the input is $Y^\vee$.
By [Gómez–Zhu, Theorem 1.1](https://arxiv.org/pdf/1302.3744#page=4),
the generalized Whittaker model of the full lift at $iT$ corresponds to the model of $Y$ at $-iN$.
In the revised formula $Y=\pi_{\tau'}^\vee$. Unitarity at the lower level and two conjugate-linear isomorphisms carry
the nonvanishing test for $\pi_{\tau'}$ at $iN$ to the required test, implying nonvanishing at the upper level.
Here we do not assume that the dimension of a Whittaker model for a real group equals the associated cycle multiplicity.

For multiplicities we separately use [Zhu, Proposition 4.4 and Remark 4.9](https://arxiv.org/pdf/1802.01774#page=21)
for the upper bound on the associated character. We also use the fact that the finite vectors of the smooth full lift form a quotient of the algebraic lift. Label the rows by the generating ends of the Jordan chains,
and write $\sigma$ for sign reversal on rows of even length and $\partial$ for column deletion. The compact group orbit $F$ at the larger end
can receive a contribution only from $\sigma\partial F$ at the smaller end. The transpose in the [compact group moment map](../lean/CombUnipotent/Unitary/CompactMoment.lean)
gives precisely this $\sigma$. Taking the contragredient introduces another transpose, and the two cancel.
Multiplicity one at the lower level thus gives an upper bound of the specified single orbit. By infinitesimal character transfer and the orbit closure bound,
each irreducible constituent contributes at the top level. Additivity and nonvanishing then give irreducibility and the exact cycle.
Finally, apply the maximal primitive ideal criterion and good parity unitarity on page 90 to complete the recursion.
Good parity unitarity itself has separately been reduced to the weakly fair theorem for ordinary unitary groups and a geometric model for each diagram.

All representation-theoretic inputs are listed in [LiftInputs.lean](../lean/CombUnipotent/Unitary/LiftInputs.lean),
and are invoked uniformly through the assumption classes above. They include the initial case starting from dimension zero and the comparison between the finite vectors of the smooth quotient and the algebraic lift.
The top-level cycles obtained by the [recursion](../lean/CombUnipotent/Unitary/Recursion.lean) distinguish the paintings.
Provided that Counting and Construction use the same representation packet, Counting (7.11) gives surjectivity,
see [Theorem 12.5](../lean/CombUnipotent/Unitary/Construction.lean).

## Scope of the original formula

Let $E_i$ be the pair of positive and negative multiplicities of rows of length $i+1$, let $s_i(E)$ be the signature after deleting $i$ columns,
and let $\bar p$ denote the interchange of the two components. Given the representation-theoretic inputs above, the quotient in the original formula is nonzero if and only if

$$
\overline{s_{i+2}(E)}\ \le\ E_i+s_{i+2}(E)\qquad(i\ge0)
$$

holds componentwise. A nonzero quotient forces nonvanishing at the lower level. By the upper bound and uniqueness of the path, each level has a unique top-dimensional orbit of multiplicity one.
Conversely, if a path exists for the original formula, let $N$ be the path matrix at the smaller end. The matrix pair given by the ordinary tensor action is then $T,-N$.
The transfer then requires precisely the nonvanishing test at $iN$ for the smaller end of the original formula.
For details see [necessity](../lean/CombUnipotent/Unitary/PrintedRank.lean),
[sufficiency](../lean/CombUnipotent/Unitary/PrintedTest.lean) and
[the bijectivity criterion](../lean/CombUnipotent/Unitary/PrintedBijection.lean).

## Scope of the conclusions

Under the ordinary tensor action, the three-box example affects the well-definedness of the specific recursive map on page 92. It gives no counterexample to the count in Counting,
the unitarity of the abstract representations or the main theorems for other types. The general conclusions above are reductions to explicitly listed classical results.
In the [proof of the main theorem for any fixed signature](../lean/CombUnipotent/Theory/TypeAPacketLocal.lean),
the central action, the associated variety bound and the top-dimensional support for each diagram first determine the good parity packet. The ordinary unitary group's
weakly fair theorem and a nonzero homomorphism then yield a positive definite form. This proof is independent of the recursion on page 92.
[Comparison by diagram and inputs still required](../lean/blueprint/src/chapters/type_a_columns.tex) lists the scope of applicability.
