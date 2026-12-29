# Matching the two oscillator centers

[AC companion](README.md) · [#173](https://github.com/jiajunma/unipotentrepn/issues/173) · [#324](https://github.com/jiajunma/unipotentrepn/issues/324) · [#327](https://github.com/jiajunma/unipotentrepn/issues/327) · [JAMS 10.7](https://doi.org/10.1090/jams/1082) · [Przebinda, (1.11) and Theorem 1.19](https://tomasz.przebinda.com/correspondence_infinites_char_1996.pdf#page=5)

This proves the central action needed for the projection test of [N5](detection.md#n5-application-to-a-projection) and the bounded modules for the dual ideal. We separate equality of operator images from calculation of their parameters. The first uses a normal form for **one** rectangular matrix. The second uses **one** polynomial vector testing both triangular actions for each partition. Neither step requires irreducibility of any theta lift.

## O1. The algebra on which to compare operators

Let $V$ be complex orthogonal of dimension $m$ and $T$ complex symplectic of dimension $2n$. Write $r=\lfloor m/2\rfloor$, $l=\min(r,n)$. Use the full groups $G=\mathrm O(V)$ and $H=\mathrm{Sp}(T)$, including zero spaces. Put
$$
 W=V\otimes T=\operatorname{Hom}(V,T),\qquad
 \omega(x,y)=\operatorname{tr}(x^*y),\qquad
 (g,h)x=h xg^{-1}.
$$
Here $v\otimes u$ sends $w$ to $B_V(v,w)u$ and $B_V(v,x^*t)=B_T(xv,t)$. Thus $\omega$ is the tensor product form. Passing to the opposite Hom convention uses this tensor identification on both sides. The two alternating forms can differ by a nonzero scalar. A scalar change of the generating vectors by a square root identifies the Heisenberg commutators and the normalized quadratic actions. In particular for [V3–V4](passage.md#v3-the-polynomial-image-in-the-actual-oscillator) with commutator $2i\Omega$ rescale to $[w,u]=\omega(w,u)$ after identifying the two spaces. The normalization of a quadratic is multiplied by the reciprocal commutator constant.

Use the Weyl algebra $\mathcal W$ with this last relation. Its filtration by generator degree has graded algebra $\operatorname{Sym}(W)$. Indeed after choosing complementary Lagrangians the sorted words are products of multiplications and derivatives, up to signs. Swapping two letters removes a pair in the correction. They are independent on a polynomial ring. If $\sum p_a(z)\partial^a=0$, take a term of highest derivative order and repeatedly commute with the coordinate multipliers according to its multi-index. This leaves $a!\,p_a$ and kills the other terms of that order. Apply to $1$ and descend. This also proves faithfulness for each such polarization.

For $S\in\mathfrak{sp}(W)$ set
$$
 Q(S)=\tfrac12\sum_j(Se_j)e^j,\qquad \omega(e^j,e_k)=\delta^j_k .
$$
The commutators and equivariance are those of V4. In particular $[Q(S),w]=Sw$. For $A\in\mathfrak{so}(V)$, $D\in\mathfrak{sp}(T)$ use $Sx=Dx-xA$. Denote the two enveloping maps by $w_G,w_H$ and their images by $B_G,B_H$. They commute. Evaluating the leading quadratic at $x$ by $u\mapsto\omega(u,x)$ gives
$$
 \tfrac12\omega(Sx,x)
   =\tfrac12\operatorname{tr}(A x^*x)
      -\tfrac12\operatorname{tr}(D xx^*).
 \tag{O1}
$$
Thus the two leading moment matrices in trace duality are $x^*x/2$ and $-xx^*/2$. Their even power traces agree up to the common factor $2^{-2j}$, by cycling rectangular factors. We will only use the even traces here.

## O2. Invariants of one rectangular matrix

We claim
$$
 \mathbf C[W]^{G\times H}
   =\mathbf C[\operatorname{tr}((x^*x)^{2j}):1\le j\le l].
 \tag{O2}
$$
The inclusion from right to left follows by conjugation. For the other direction choose hyperbolic pairs $e_i,f_i$ in $V$ and symplectic pairs $p_i,q_i$ in $T$, with $B_V(e_i,f_i)=B_T(p_i,q_i)=1$. Pairings between different pairs are zero. Consider the linear family
$$
 e_i\longmapsto p_i,\qquad f_i\longmapsto c_i q_i
 \qquad(1\le i\le l).
$$
If $m\le 2n$ is odd, send the remaining unit vector to $p_{l+1}$. Otherwise send every remaining vector to zero. On the paired directions $x^*x$ has eigenvalues $-c_i,c_i$. The remaining directions contribute zero. Suppose the $c_i$ are nonzero with distinct squares.

The translates of this family contain a dense open subset. Here is the verification in the two rectangular ranges.

* For $m\le2n$ use the open subset of injective maps with $x^*x$ of simple spectrum, allowing the single forced zero in odd dimension. A skew matrix with that spectrum has a basis of paired eigenvectors, since eigenvectors pair only at opposite eigenvalues and the form is perfect. The zero eigenline, when present, is nondegenerate. Normalize these bases in $V$. The corresponding images in $T$ have precisely the alternating Gram matrix of the model. The nondegenerate paired subspaces can be identified and their perpendicular complements matched. In odd dimension the remaining image is a nonzero vector in that complement. Add a partner pairing to one and complete a symplectic basis. This extends the identification to $H$.
* For $m>2n$ use surjective maps with nondegenerate kernel and $xx^*$ of distinct nonzero eigenvalues. Openness of nondegeneracy follows in kernel charts, or from invertibility of $xx^*$. Restrict to the perpendicular complement of the kernel. There $x$ is invertible onto $T$ and $x^*x$ has the same eigenvalues as $xx^*$. The preceding paired argument applies. Extend over the kernel by a symmetric isometry.

Both open sets contain the indicated family for general $c$, so are dense in their respective affine spaces. This verification works also for $l=0$, including the single orthogonal line mapping nontrivially into a symplectic space. If a space is zero the ring is just the scalars.

It follows that an invariant polynomial is determined by its restriction to this family, which is polynomial in the $c_i$. Permutations of the pairs and independent changes of their signs do not alter the orbit there, by the same classification with a different ordering of the eigenvectors. In particular interchanging one pair is allowed in the **full** orthogonal group. The restriction is symmetric in the squares. These symmetric polynomials are generated by the first $l$ power sums, which here are half the even traces. The elementary argument in Z4 proves this assertion. Subtract the resulting trace polynomial. The difference vanishes on a dense open set, hence everywhere, proving (O2).

## O3. The intersection in the Weyl algebra

Let $Z_G=U(\mathfrak{so}(V))^G$ and $Z_H=U(\mathfrak{sp}(T))^H$. We have
$$
 B_G\cap B_H
   =\mathcal W^{G\times H}
   =w_G(Z_G)=w_H(Z_H).
 \tag{O3}
$$
Every element of $B_G$ is fixed by the full opposite group $H$ by equivariance of $Q$, and likewise for $B_H$. The images of $Z_G,Z_H$ are invariant on both sides. Conversely the highest symbol of an invariant element of $\mathcal W$ is invariant. By O2 it is a polynomial in the even traces, chosen homogeneous in their degrees $4j$ by comparing degrees. To realize each generator from either side take the PBW symmetrization of the corresponding trace polynomial on the dual of the Lie algebra. It is fixed by that whole group and by (O1) its image has the desired symbol after multiplying by $2^{2j}$. Subtract the same polynomial in these lifts and descend in Weyl degree. Constants lift on both sides. Thus every invariant belongs to both images. This proves all inclusions before any central faithfulness assertion, including when $l=0$.

The invariant centers themselves are generated by the indicated symmetrizations of even power traces, allowing all positive $j$. This follows by [Z4](trace.md#z4-singular-rows-and-an-optional-center-check) or by restriction of invariant symbols to the dense regular diagonal and induction in PBW degree. Hence the principal antiautomorphism $S(Y)=-Y$ fixes these centers pointwise. Reversing and negating an evenly symmetrized word leaves its sum unchanged. The even orthogonal Pfaffian, which changes sign under the other component, is outside this invariant-center test.

## O4. One coefficient with two highest weight restrictions

Use the triangular decompositions in [GoodOscillatorHarishChandra](../../../CombUnipotent/Theory/GoodOscillatorHarishChandra.lean). Here are explicit choices of the triangles, the evaluations and the joint tests. Use diagonal weights for the first vectors of the paired bases in O2. Take the orthogonal positive roots of Z2. On the symplectic side take
$$
 e_i-e_j\quad(i<j),\qquad -e_i-e_j\quad(i<j),\qquad -2e_i.
$$
In this display $e_i$ denotes a weight coordinate. This system is obtained from the usual one by reversing and negating the ordered coordinate list. Thus the two half sums have coordinates
$$
 \rho^G_i=m/2-i,\qquad \rho^H_i=-i
 \qquad\text{with indices starting at }1 .
$$
Equivalently count the terms containing the given coordinate. Conjugation by a signed permutation implements the change of positive roots, so for full invariant centers the polynomials of Z4 are unchanged. On either enveloping algebra use the PBW coefficient of the highest line, setting the torus equal to $\lambda-\rho$ in lower–diagonal–upper order and killing every word with a strict factor. The opposite evaluation uses upper–diagonal–lower order and $-\lambda+\rho$. Reversal with $Y\mapsto-Y$ interchanges them, by the definition on ordered words. O3 and Z4 therefore give the required two evaluations also for singular parameters. This supplies the two triangles before any polynomial vector is chosen.

Write $P=\langle p_1,\ldots,p_n\rangle$. Realize $\mathcal W$ on $\operatorname{Sym}(V\otimes P)$. The generator $v\otimes p_i$ multiplies by $z_{vi}=v\otimes p_i$, and $v\otimes q_i$ differentiates by **minus** contraction in column $i$ using $B_V(v,-)$. These formulas give the commutator in O1. The following formulas for the induced Lie action follow directly by substituting these generators in $Q$.

* $\mathfrak{so}(V)$ acts by the ordinary derivation on the row labels. Its constant correction vanishes because a skew matrix has trace zero.
* The $\mathfrak{gl}(P)$ block $E_{ij}$ sends each column $j$ to column $i$ as a derivation, with an additional scalar $(m/2)\delta_{ij}$. Indeed the action on the creation space of a block $A$ preserving both summands is $\sum A_{ab}(z_a\partial_b+\partial_bz_a)/2$. Apply this also to the preceding block.
* The remaining positive symplectic root spaces act by second derivatives contracting two columns through $B_V$. Those in the opposite direction act by invariant quadratic multipliers. For example a symmetric block sending $p_i$ to $q_j$ and $p_j$ to $q_i$ gives a nonzero multiple of $\sum_{a,b}(B_V^{-1})_{ab}\partial_{ai}\partial_{bj}$ in the chosen paired basis for $m>0$, with the diagonal block having the corresponding half factor. This follows since the second factor dual to a creation vector is a negative annihilation vector. Only the vanishing of these operators on the test and the adjoint root spaces matter.

In the next formula use $e_a$ for the isotropic basis vector of $V$. For a decreasing list $u_1\ge\cdots\ge u_l\ge0$ of integers, let $u_{l+1}=0$ and put
$$
 v_u=\prod_{j=1}^l
 \det(z_{e_a b})_{1\le a,b\le j}^{\,u_j-u_{j+1}}.
$$
This is nonzero by the diagonal monomials, including the empty product. Every positive root vector for the orthogonal group or for $\mathfrak{gl}(P)$ kills it. On the first isotropic basis vectors each acts by zero or by replacing a later row or column by an earlier one. A determinant involving the later label already contains the earlier one. Every contracted second derivative kills it because $B_V$ vanishes on $\langle e_a\rangle$. The row and column degrees are $u_i$ up to $l$ and zero afterwards. Thus the two **shifted** highest weights have entries
$$
 \lambda_i(u)=u_i+m/2-i
 \tag{O4}
$$
to ranks $r$ and $n$ respectively, padding $u$ by zeros. In particular the scalar $m/2$ on the symplectic side is essential even for the test $u=0$.

Here is a common coefficient that also works on the lower side of both triangles. Give the variables orthonormal linear labels in the paired basis, including the last unit vector when needed. Give distinct monomials zero inner product and the monomial of exponents $a$ squared norm $\prod a_j!$. A multiplier has adjoint the matching derivative. The matrix of $B_V$ in this basis is real, symmetric and its own inverse. Adjoint on orthogonal derivations therefore takes a root space to the opposite one, as can also be seen by transposing the paired matrix units. The same holds for the column derivations, and the adjoint of a quadratic multiplication lies in the span of the contractions just described. Consequently
$$
 f_u(D)=\frac{\langle v_u,Dv_u\rangle}{\langle v_u,v_u\rangle},
 \qquad\text{linear in the second factor},
$$
satisfies $f_u(1)=1$, $f_u(Dw(p))=0$, $f_u(w(b)D)=0$ and
$f_u(Dw(h))=(\lambda(u)-\rho)(h)f_u(D)$ for either action $w$, every positive $p$, negative $b$ and torus element $h$. These are exactly [Highest](../../../CombUnipotent/Howe/CenterFunctional.lean) for both pullbacks of **one** functional. In particular evaluating an ordered PBW expansion on it gives the corresponding central character.

For [Tests](../../../CombUnipotent/Howe/CenterTests.lean) on the actual representation, regard $f_u$ as a linear functional on $\mathcal W$. The original oscillator action of $\mathcal W$ is injective on the polynomial Gaussian subspace by O1 and V3, with Lie action given by V4. On the Schwartz space the finite words are continuous, so the same equality of Lie operators holds there by density. This gives the same functional on the image algebra in either model. Extend linearly to the ambient endomorphism space by a basis complement if the test is requested there. It need have no continuity on that larger space. This uses two faithful algebra maps and avoids any comparison of Hilbert completions of the two polarizations.

## O5. The longer parameter and deletion of one row

Suppose the target $s$ has rank $R$ at least the source rank $l$ of $a$. Choose for every target invariant $z$ a source invariant $z'$ with $w_s(z)=w_a(z')$, by O3. The equality of their O4 coefficients reads
$$
 \chi^a_{\lambda(u)}(z')
 =\chi^s_{\lambda(u)\,\sqcup\,(m/2-l-j)_{1\le j\le R-l}}(z),
 \tag{O5}
$$
where $\lambda(u)$ is truncated to length $l$. This is a polynomial identity in $l$ variables. Substitute $u_i=b_i+\cdots+b_l$ and let the $b_i$ vary independently over nonnegative integers. A polynomial vanishing on this grid is zero by induction in the number of variables and the univariate root bound. Translation and the triangular substitution are invertible. Thus (O5) holds with **any** $\lambda$ of length $l$. In particular the operator image is faithful on the smaller invariant center by Z4. This proves uniqueness of the included element $z'$ even if the indexing set for central elements has repetitions. Equality of evaluations for all $\lambda$ conversely suffices for an operator match, by comparison with the already existing $z'$.

In the notation $N=|s|$, $M=|a|$ of defining dimensions, the entries to append, **doubled**, are
$$
 \begin{cases}
 N-2(l+1+i), & s\text{ orthogonal},\\
 N-M-2i, & s\text{ symplectic},
 \end{cases}
 \qquad 0\le i<R-l.
$$
In the first case $m=N$. In the second case $m=M$, $N=2R$, and we reversed the order and negated all entries, which leaves the multiset of squares unchanged. This is [Neutral.tail](../../../CombUnipotent/Analysis/IntegralTenRanks.lean), including the metaplectic and quaternionic cases. Together O3–O5 prove both assertions of [Przebinda](../../../CombUnipotent/Analysis/IntegralTenCenter.lean) on the actual operator images.

Now write the target dual partition as $(x,\xi)$ where $x>0$, and the source partition as $\xi$. Relative to their partition sizes the offsets of the defining dimensions are $+1$ for $B$, $-1$ for $C,C^*$ and zero for $D,D^*,M$. The pairs are $B,M$ and $D,C$ and $D^*,C^*$ in either order. Hence $R=\lfloor(x+|\xi|)/2\rfloor$, $l=\lfloor|\xi|/2\rfloor$. For orthogonal target $M$ is even and $N-M=x+1$. For symplectic target $N-M=x-1$. Thus every added doubled entry equals $x-1-2i$. The number of entries is $\lfloor x/2\rfloor$, with one extra zero exactly when $x$ and $|\xi|$ are both odd. This is exactly the positive half of the row of weights $x-1,x-3,\ldots,1-x$ together with the new paired zero when applicable. Indeed among the zero weights of all odd rows we keep one per pair, leaving a single zero unused for odd size. It follows that the shorter half-neutral list and this tail give the longer one up to permutation, with all repetitions retained. This is the arithmetic behind `Przebinda.character`.

## O6. Scalar action on all three lifts

Take the given central scalar action on the **source** $X$. In the algebraic quotient with diagonal relations,
$$
 [(w_s(z)P)\otimes v]=[(w_a(z')P)\otimes v]
       =[P\otimes S(z')v]=\chi^a_\lambda(z')[P\otimes v].
$$
The second equality follows by moving the Lie generators one at a time, in reverse order with negative signs. O3 gives the last one. This calculation is valid on the entire quotient including extensions between simple factors. For the full smooth quotient and its integral quotient apply [V5–V7](passage.md#v5-the-common-relation-space) to transfer the equation to the compact-finite vectors. Since the differentiated operators are continuous and these vectors are dense, the equation holds on the smooth spaces as well. Equivalently one can run the same relation calculation in the smooth tensor product on elementary tensors and extend by continuity. Twisting on either side by the determinant signs or the component characters in the construction leaves the Lie action unchanged.

For the initial empty partition the possible groups have rank zero, so their invariant enveloping algebra is the scalars. This includes the nontrivial central sheet in metaplectic rank zero. Apply O5 and the preceding calculation inductively to [the histories](histories.md#h5-integral-and-full-histories). This proves JAMS **10.7** on the source of the projection in 10.9 as well as on its quotient. It does not use projection injectivity, simplicity or nonvanishing. Combining with equality of cycles there and N5 gives injectivity in every such history.

For a port use O2–O3 for [#324](https://github.com/jiajunma/unipotentrepn/issues/324), O4 for [#327](https://github.com/jiajunma/unipotentrepn/issues/327) and the [spectral and model comparisons](../HOWE.md#spectral-comparison-in-lemma-107) for O5–O6, with the same triangles in both inputs of [registered_transfer](../../../CombUnipotent/Howe/CenterRegistry.lean). The proof here constructs those inputs in ordinary mathematics. A Lean use of the comparison theorem still requires the actual maps and triangles.
