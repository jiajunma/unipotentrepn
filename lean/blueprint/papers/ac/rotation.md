# A formal rotation in the balanced case

[AC companion](README.md) · [#496](https://github.com/jiajunma/unipotentrepn/issues/496) · [The rectangular graph](rectangular.md) · [The polynomial realization](passage.md) · [JAMS 3.6, 5.2 and 11.8](https://doi.org/10.1090/jams/1082)

## GR1. The parity obstruction at complementary ranks

Use a balanced first deletion in $C$ or $M$, so $d=1$. Keep $n,r,k,l,P,Q,Z,T$ from GP1 and let $2\ell$ be the defining dimension **two** deletions below the target. By H2,
$$
                    \ell=n-r-1 .
 \tag{GR1}
$$
Indeed for equal first rows $x$ the smaller orthogonal shape has first column $x+1$, hence $2\ell=n-x-1$, while $2r=n+x-1$. The assertion includes $\ell=0$.

Assume the smaller simple $T$ in (SC2) belongs to the preceding constructed family. Later this will be by induction on a shorter list. Its orthogonal output twist on $H=\mathrm O(P)\times\mathrm O(Q)$ has the form
$$
                     \chi(h)=\det(h_P)^{e_P}\det(h_Q)^{e_Q}.
$$
This includes any final determinant. We prove the following exclusion.
$$
         e_P+e_Q\ \text{odd}
       \quad\Longrightarrow\quad
          \text{the opposite maximum is strictly less than }n-k .
 \tag{GR}
$$
This assertion only needs the existence of the nondegenerate rank-$k$ chart on the chosen side. The sign ordering of $P,Q$ is arbitrary, with the exponents read in that ordering.

## GR2. The preceding oscillator on the two row blocks

The polynomial presentation of [PG1](good-pairs.md#pg1-the-input-from-the-painted-construction) gives a surjection onto the shorter constructed pair $T$ from a module
$$
       \chi\otimes \mathbf C[X,Y]\otimes E,
         \qquad X\in\operatorname{Mat}_{k,\ell},\quad
                Y\in\operatorname{Mat}_{l,\ell}.
 \tag{GR2}
$$
Here $E$ is the input to that algebraic step with all its own twists. The orthogonal action on $E$ is trivial. We only need the row group $H$ and the orthogonal Lie algebra in (GR2). A subquotient would work as well. Before the twist, $H$ acts by pullback under left changes of rows and fixes the vacuum by V4. The two blocks use opposite polarizations. Choose the symplectic basis in the preceding space so the first block has positions $X$ and the second has positions $Y$ in the opposite order as in GC1, interchanging the two symplectic summands if needed. Scale the paired letters to give unit differentiation brackets, which is possible by the nondegenerate pairing in O1. In this notation the orthogonal Lie letter $L=\begin{pmatrix}a&b\\-b^t&d\end{pmatrix}$ acts by
$$
 \begin{split}
  \Omega(L)={}&-(aX)\cdot\partial_X-(dY)\cdot\partial_Y\\
              &-\sum_{i,j,t} b_{ij}
                   \left(X_{it}Y_{jt}
                   +\partial_{X_{it}}\partial_{Y_{jt}}\right).
 \end{split}
 \tag{GR3}
$$
To check the signs, the two columns of Weyl letters on which the pullback fields act are $(X,\partial_Y)^t$ and $(-\partial_X,Y)^t$ in block notation. Commutator with (GR3) is multiplication on both by $-L$. The symmetrized constant is zero since $a,d$ have trace zero. The determinant twists have zero differential. This gives (GR3) directly on the polynomial algebra, without any integration of a noncompact exponential on the actual representation.

## GR3. Rotation of the vacuum and creation operators

Use
$$
 \begin{gathered}
  \Delta=\det(1+Z^t Z)=\det(1+ZZ^t),\\
  g=\begin{pmatrix}1&-Z^t\\ Z&1\end{pmatrix}
                 \begin{pmatrix}C&0\\0&D\end{pmatrix},\qquad
     C^t(1+Z^t Z)C=1,\quad D^t(1+ZZ^t)D=1.
 \end{gathered}
 \tag{GR4}
$$
The graph and its perpendicular have these orthonormal frames and $g$ is orthogonal. Over formal series at zero choose $C=(1+Z^t Z)^{-1/2}, D=(1+ZZ^t)^{-1/2}$ by binomial expansion, so $g(0)=1$ and both determinants equal $\Delta^{-1/2}$. For an ordinary derivative $\partial$ in $Z$ put $L=(\partial g)g^{-1}$. The first block of $\partial g=Lg$ gives
$$
       (\partial C) C^{-1}=a+bZ,\qquad
       \partial Z=-b^t+dZ-Za-ZbZ .
 \tag{GR5}
$$

There is a formal operator $B(g)$ on the polynomial vectors with constant term the identity, satisfying
$$
       \partial B(g)=\Omega((\partial g)g^{-1})B(g)
                    =B(g)\Omega(g^{-1}\partial g).
 \tag{GR6}
$$
We give its construction. Its value at $1$ is
$$
       \psi_g=(\det C)^{-\ell}\exp(\operatorname{tr}(Y^t Z X)).
 \tag{GR7}
$$
In fact applying $\Omega(L)$ to the exponential gives the mixed polynomial with matrix $-b^t+dZ-Za-ZbZ$ times the exponential, and the scalar $-\ell\operatorname{tr}(bZ)$ from differentiating a linear coefficient in the mixed second derivatives. These are the derivatives of the exponent and prefactor by (GR5). Thus (GR6) in its first form holds on the vacuum.

For a polynomial $P(X,Y)$ define
$$
 B(g)P=P\big(C^t(X+Z^t\partial_Y),\ D^t(Y+Z\partial_X)\big)\psi_g .
 \tag{GR8}
$$
These are the transformed creation letters obtained by applying $g^{-1}=g^t$ to the two block columns in GR2. The transformed annihilators are $C^t(\partial_X-Z^tY)$ and $D^t(\partial_Y-ZX)$. They kill $\psi_g$. The transformed letters satisfy the same brackets by orthogonality, including commutation of all creation letters. Hence $B(g)$ intertwines every letter with its transform, by moving annihilators to the right. Differentiating each transformed column using $\partial(g^{-1})=-g^{-1}L$ gives its commutator with (GR3). This proves the first equation (GR6) for all polynomials. Intertwining the symmetrized quadratics gives the second, since the conjugate Lie letter is $g^{-1}Lg$. Every formal coefficient of $B(g)$ is a finite combination of enveloping operators. For example differentiate along $Z\mapsto tZ$ in the first equation of (GR6), start at the identity and solve in successive $t$ degrees. The term of degree $j$ in $t$ is homogeneous of degree $j$ in $Z$. This also shows that any Lie-stable submodule and quotient in (GR2) inherits the formal operator and (GR6). We write it as $B_T(g)$ on $T$. Its constant term is the identity, so it has a formal inverse.

After factoring out $\psi_g$ the expression (GR8) is a polynomial in $X,Y,Z,C,D$. Indeed conjugating a derivative through the exponential adds a linear polynomial, and each fixed $P$ requires finitely many such operations. Call the remaining polynomial $\mathcal P_g(P)$. It makes sense for all frames in (GR4). Replacing $(C,D)$ by $(Ch_P,Dh_Q)$ gives
$$
          \mathcal P_{gh}(P)=\mathcal P_g(\rho(h)P),
 \tag{GR9}
$$
where $\rho$ is the **untwisted** compact action on the polynomials. This follows by multiplying the two transformed creation columns by $h_P^t,h_Q^t$. The identity concerns the polynomial after the prefactor has been removed, so neither determinant component requires a path from the identity.

## GR4. The character in the frame change

On $\Delta\ne0$ use $\mathcal J$ of GP2 in the transported frame $g$ of (GR4). A section $v$ has a regular value $v_g$ on the space of these frames and satisfies $v_{gh}=h^{-1}v_g$ in $T$. The value is a finite sum of vectors times regular coefficients in $Z,\Delta^{-1},C,D$. Indeed this space of frames is an affine locus given by (GR4) with $\Delta$ inverted. The bundle description in GP3 pulls back to a trivial one there. The two frame inverses are already polynomial by their Gram identities.

Lift $v_g$ to a finite sum in (GR2) with the same covariance in the frame variables. To do this first lift the finitely many coefficient vectors, then average the lift under right frame translation coupled with the action on (GR2). This uses the compact forms of the two row groups and only a finite span of translates. It preserves the image since the original value is invariant under the coupled action. For a subquotient first lift to its giving submodule. Denote the resulting covariant expression by $\tilde v_g$. Apply $\mathcal P_g$ to the polynomial factors of this expression. By (GR9) the result transforms under right frame change by $\chi^{-1}=\chi$. Thus it can be written
$$
       (\det C)^{e_P}(\det D)^{e_Q}
                   \sum_j Q_j(Z,\Delta^{-1},X,Y)\otimes u_j ,
                   \qquad u_j\in E .
 \tag{GR10}
$$
For a direct proof divide by the two displayed powers, using $(\det C)^{-1}=\Delta\det C$ and the analogous identity for $D$. This gives an invariant polynomial expression with $\Delta$ inverted. Average a polynomial representative over the two right orthogonal groups. By [OC2](isometry-chain.md#oc2-central-action-and-invariant-generation) the coefficients use the frames only through $CC^t=(1+Z^t Z)^{-1}$ and $DD^t=(1+ZZ^t)^{-1}$. This proves (GR10) with only powers of $\Delta$ as denominators.

Pass now to the formal frames at zero. The operator which changes the differential equation (GP5) into ordinary derivatives is
$$
                G=(\det C)^{n-r}B_T(g),
                  \qquad
                G\nabla_\partial v_g=\partial(G v_g).
 \tag{GR11}
$$
This follows by (GR6) on $T$. Before mapping to $T$, the expression for $G v_g$ from (GR7) and (GR10) has the exponential in (GR7), the polynomial factors $Q_j$ and a single remaining scalar
$$
    (\det C)^{n-r-\ell+e_P}(\det D)^{e_Q}
             =\Delta^{-(1+e_P+e_Q)/2}.
 \tag{GR12}
$$
Here (GR1) is essential. If $e_P+e_Q$ is odd the exponent is an integer. Thus after multiplying the section by a sufficiently large positive power of $\Delta$, the transformed lift has the form
$$
             \exp(\operatorname{tr}(Y^t ZX))
                           \sum_j P_j(Z,X,Y)\otimes u_j
 \tag{GR13}
$$
with polynomial coefficients in **all** variables. This equality is in the full polynomial oscillator with formal $Z$ coefficients. In the subquotient case the original transformed lift takes values in the giving submodule by (GR6). The polynomial factors on the right need not separately belong to that submodule.

## GR5. The rank exclusion

Let $\mathcal I$ be generated by the size-$(\ell+1)$ minors in the ordinary matrix of derivatives in $Z$. Each such operator kills the exponential in (GR13) since its matrix of linear coefficients is $YX^t$ of rank at most $\ell$. The product rule lowers the polynomial degree in $Z$ by at least one when a minor acts on a polynomial times the exponential, just as in [GH2](gram-heat.md#gh2-polynomial-heat-calculation). Hence a common power of $\mathcal I$ kills (GR13). This passes to $T$. It gives the same annihilation by actual differential operators on $\mathcal J_\Delta$ by (GR11) and faithfulness of formal restriction at the zero graph.

For the last faithfulness assertion the graph base is the irreducible principal open in an affine matrix space. The transported bundle has finite-dimensional subbundles containing any given regular section in its restriction to the frame variety. Take the finite stabilizer span of the displayed coefficients in the fibre and descend as in DL3. A formal germ of such a section is zero only if the section is zero. Indeed the local finite module embeds in its completion by the intersection argument of [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection). Restricting to our formal frame trivializes the completed bundle, by (GR4) and the base-point transport isomorphism. Thus the section vanishes on an open, and, in finite trivializations on the irreducible base, vanishes everywhere. Equivalently the finite projective module is torsion-free over the position domain.

Take a nonzero section from the global simple $\mathcal J$. Its restriction is nonzero since the kernel of the nonzero localization at $\Delta$ is stable under $H$. After multiplying by the required power of $\Delta$ the section is still nonzero, and the differential identities hold before localization by the same injection. Inverse exchange on the graph means that in $\mathcal R$ of (GP3) this vector is killed by a power of the ideal of size-$(\ell+1)$ minors in the position $D$. Since the ideal is $H$-stable, the set of vectors locally killed by its powers is an equivariant differential submodule. For derivatives this follows by commuting one derivative through a product of ideal factors, and $B'$ commutes. By simplicity this is all of $\mathcal R$. Thus its coordinate rank is at most $\ell$.

If the opposite maximum were $l=n-k$, (GP6) would require a rank at least $n-r=\ell+1$. This contradiction proves (GR) by (MR). The proof applies to either polarization, since interchanging the two blocks does not change $e_P+e_Q$.

For $\ell=0$ the exponential is one, the remaining scalar in the odd case is $\Delta^{-1}$ and the polynomial expression after clearing has derivatives of high order zero. Then (GP6) requires a positive rank. With either block of size zero this is already impossible on dimensions. This includes the elementary cases of a single nonzero orthogonal sign. The argument uses the given twist presentation of $T$ and works if a determinant is trivial on an empty group.

For [#496](https://github.com/jiajunma/unipotentrepn/issues/496) the proposed declarations are `BMSZ.AC.PacketDescent.formal_orthogonal_motion`, `oscillator_graph_rank` and `exclude_complementary_parity`. The only representation-theoretic input specific to $T$ is the preceding polynomial presentation (GR2), supplied one step earlier in the exhaustion induction.
