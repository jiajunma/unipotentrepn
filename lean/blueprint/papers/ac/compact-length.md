# A uniform bound at a singular inducing parameter

[Proposition 9.5](induction-proof.md) · [C6](compact.md#c6-finite-generation-at-a-possibly-singular-parameter) · [The algebraic criterion #238](https://github.com/jiajunma/unipotentrepn/issues/238) · [Compact detection #60](https://github.com/jiajunma/unipotentrepn/issues/60) · [The inducing lattice #460](https://github.com/jiajunma/unipotentrepn/issues/460)

In C6 a nonzero minor for each compact type gives a separate bound for that type. Infinitely many such bounds need not have a maximum. We prove finite length for the precise auxiliary module used there, and then obtain a common bound. The proof below uses only the classical matrix pair, elementary compact averaging and finite-dimensional operator identities. In particular the auxiliary module need not be the space of vectors of a smooth representation.

## CLF1. One polynomial on the tensor with the defining space

Use the real compact group $K_0$ with all sheets from [C1](compact.md#c1-the-actual-groups), its classical matrix space $V$, and an algebraic pair module $W$ as in [B1](cycles.md#b1-three-actions-and-two-supports). Suppose $W$ has finite multiplicities for $K_0$ and the ascending chain condition on pair submodules. We shall prove the descending chain condition. The case $W=0$ is immediate. When $V=0$ the compact group is finite, including the rank-zero cover. The finite regular representation contains every simple type by mapping a group basis to the translates of a nonzero vector, then splitting by [CFM1](compact-fibres.md#cfm1-a-compact-mean-from-finite-dimensional-spaces). Thus $W$ is finite dimensional. Assume $n=\dim V>0$.

Equip $V$ with the positive Hermitian form in C1. Write $\mathfrak k_0$ for the compact Lie algebra in the defining matrices. Choose a real basis $a_1,\ldots,a_r$ orthonormal for $-\operatorname{tr}(ab)$. These are skew Hermitian and trace zero, the latter by the bilinear isometry condition. On the complementary real directions choose a basis $b_j$ orthonormal for $\operatorname{tr}(ab)$. Those directions are Hermitian by differentiating the adjoint formula in C8, and the two spaces are orthogonal by conjugating by $L$. Trace is real on the real form since the elements commute with $J$. The union is a real basis, hence gives a complex basis after complexification. Put $D$ for the Lie action on $W$.

On $Z=\operatorname{Hom}_{\mathbf C}(V,W)$ take the diagonal action $g f=\rho(g)f g^{-1}$ and its differentiated version $X\cdot f=D(X)f-fX$. Consider
$$
 T f=\sum_i D(a_i) f a_i-\sum_j D(b_j) f b_j,\qquad
 M f=\sum_i D(a_i) f a_i .
$$
The first formula contracts against the inverse tensor of $-\operatorname{tr}(XY)$ on the whole Lie algebra. The tensor is independent of the dual basis used. Indeed under the pairing it represents the identity, and cyclicity of trace makes the identification equivariant. Thus $T$ commutes with the full diagonal compact action, including disconnected elements. It commutes with the Lie action as well. In a dual basis $u_\nu,u^\nu$ the commutator uses the tensor
$$
 \sum_\nu [X,u_\nu]\otimes u^\nu +u_\nu\otimes [X,u^\nu],
$$
which corresponds to the commutator of $\operatorname{ad} X$ with the identity. For the grading $S=L/\alpha$, where $\alpha=1$ for $L^2=1$ and $\alpha=i$ for $L^2=-1$, right composition $R_S$ is an involution commuting with the diagonal compact group. Since $S$ commutes with the $a_i$ and anticommutes with the $b_j$,
$$
                        2M=T+R_S T R_S .
                        \tag{L1}
$$

The space $Z$ has finite compact multiplicities. In fact
$\operatorname{Hom}_{K_0}(\tau,Z)=\operatorname{Hom}_{K_0}(\tau\otimes V,W)$ by evaluation, and the finite test splits as a finite sum of simple types by CFM1. Hence on each full isotype of $Z$, the operator $T$ satisfies a nonzero polynomial by linear dependence of its powers. For $w\in W$ the rank-one maps $\ell\otimes w$ lie in finitely many such isotypes since $w$ has finite compact span. A product of their polynomials kills every one of these maps.

For a nonzero polynomial $p$ set $W_p=\{w:p(T)(\ell\otimes w)=0\text{ for every }\ell\in V^*\}$. These are pair submodules. The compact statement follows by translating $\ell$, and the Lie statement by writing
$$
 \ell\otimes D(X)w=X\cdot(\ell\otimes w)+(\ell\circ X)\otimes w .
$$
The family is directed since $W_p+W_q\subset W_{pq}$. By the ascending chain condition choose a maximal member. It contains every other member and their union is $W$, so **one** nonzero polynomial $p$ satisfies $p(T)=0$ on $Z$. Every expression defining $T$ preserves maps with values in any pair submodule. Consequently the same polynomial kills the analogous operator on $\operatorname{Hom}(V,Y)$ for each pair subquotient $Y$ of $W$, by lifting maps on the finite-dimensional source. Finite compact multiplicities and local finiteness pass to $Y$ by complete reducibility on finite spans. No norm on $W$ as a whole has been used.

## CLF2. Two traces bound one compact type in every nonzero subquotient

Fix a nonzero $Y$ as in CLF1. In this section use $D,Z,T,M$ for the operators with $Y$ as coefficient space. On any locally finite compact module $U$ let $C_U=-\sum_i d_U(a_i)^2$. This commutes with $K_0$ by invariance of the compact trace form. It is nonnegative on each finite compact span in an invariant inner product and scalar on every simple type by the eigenvalue argument. Use the algebraic direct sum of invariant inner products on simple summands in $Y$. Such a splitting follows by choosing a maximal independent sum of simple submodules, since every vector lies in a finite completely reducible space. Give $\operatorname{Hom}(V,Y)$ the corresponding Hilbert–Schmidt form on each finite span. All inequalities below are finite-dimensional.

Put $c=\inf\{\lambda:C_Y=\lambda\text{ on a simple type occurring in }Y\}$. Let $b\ge0$ bound the absolute values of the roots of the one polynomial of CLF1. On a full simple isotype $Z_\sigma$ with compact scalar $\gamma$, expansion of the square of $D(a_i)f-fa_i$ gives
$$
          C_Z f=C_Y f+ f C_V+2M f .
          \tag{L2}
$$
Each summand commutes with $K_0$. This isotype is finite dimensional, stable under $T$ and $R_S$. The trace of $M$ there equals that of $T$ by (L1) and is real by (L2). The real part of the trace of $T$ is bounded below by $-b\dim Z_\sigma$ by triangularization, even if $T$ has a nilpotent part. Taking traces in (L2) gives $\gamma\ge c-2b$. The bound on each isotype gives $C_Z\ge(c-2b)1$ as an operator inequality. One can check this last assertion on any finite compact span by diagonalizing its self-adjoint compact operator.

Choose a simple summand $U\subset Y$ on which $C_Y=\lambda$ with $c\le\lambda<c+1$. Put $h=\|C_V\|$ and $B=(1+h+2b)/2$. Restrict (L2) to the stable space $\operatorname{Hom}(V,U)$. The eigenvalues $\mu$ of $M$ there satisfy
$$
          -B\le\mu\le\sqrt{h\lambda}.
$$
For the second inequality, pair $M f$ with $f$. The sum of the squared norms of $D(a_i)f$ equals $\lambda\|f\|^2$, and the sum for $f a_i$ is at most $h\|f\|^2$. Moving one skew-adjoint operator across the inner product and applying Cauchy–Schwarz proves the bound. The first inequality follows directly from (L2).

The trace of $f\mapsto P f Q$ on this space is $\operatorname{tr}(P)\operatorname{tr}(Q)$ by matrix units. Using $\operatorname{tr}a_i=0$ and $\operatorname{tr}(a_j a_i)=-\delta_{ij}$ gives
$$
        \sum \mu=0,\qquad
        \sum \mu^2=-\sum_i\operatorname{tr}_U(D(a_i)^2)
                    =\lambda\dim U.
$$
Sum $(\mu+B)(\sqrt{h\lambda}-\mu)\ge0$ over the $n\dim U$ eigenvalues. The linear term disappears, so
$$
          \lambda\le nB\sqrt{h\lambda},\qquad
          \lambda\le n^2B^2h .
          \tag{L3}
$$
If $h=0$ or $\lambda=0$ the first inequality already gives the conclusion without division. This proves a uniform bound depending on $W,V$ for a type of **every** nonzero subquotient. The calculation uses the trace of $T$ on the full isotype and the two moments of $M$ on the smaller tensor with $U$. The latter space need not be stable under $T$.

## CLF3. A finite-dimensional subspace detects strict inclusions

Let $R=n^2 B^2 h$ as in CLF2. On any unitary simple type with compact scalar $\lambda\le R$, a real compact direction $X=\sum_i x_i a_i$ has differential of norm at most $\sqrt R\|x\|_2$. Indeed the sum of the squares of the norms of the $d_U(a_i)v$ is $\lambda\|v\|^2$. Integrate along the one-parameter group through the identity to get
$$
              \|\rho_U(\exp X)-1\|\le\sqrt R\|x\|_2 .
$$
This gives a common neighbourhood of the identity on which that difference is at most $1/3$. The matrix logarithm near $1$ is given by the convergent power series in $g-1$. It commutes with the real and compact structures, and the bilinear adjoint gives $\log(g^*)=\log(g^{-1})=-\log g$ there, so the logarithm belongs to the compact Lie algebra. The local sheet through $1$ lifts this description unchanged. This works if the identity component consists of one point.

Take a normalized compact polynomial $b_m$ as in [V1](passage.md#v1-an-elementary-compact-approximation) with $m$ large enough that the average of $\rho_U(g)$ against $b_m$ differs from the identity by less than $1$ for every such $U$. To see uniformity, use $1/3$ on the common neighbourhood and $2$ globally in the last estimate of [CFM1](compact-fibres.md#cfm1-a-compact-mean-from-finite-dimensional-spaces). Thus one convolution is invertible on each of these types.

On $W$ its image lies in a finite-dimensional subspace $D_0$. Indeed take the finite left-translate span $E$ of $b_m$. For fixed $w$ the map $E\to W$ sending $f$ to $\int f(g)\rho(g)w\,dg$ intertwines left translation with $\rho$. Every image is in the sum of the full isotypes of $W$ associated to the finitely many types of $E$. This sum is finite dimensional by the multiplicity hypothesis and serves as $D_0$. The integral exists in the finite span of $w$ and commutes with passing to invariant subspaces and quotients.

If $W_1\subsetneq W_2$ are pair submodules, apply CLF2 to $W_2/W_1$. Lift a nonzero vector of the detected simple type to $W_2$ and apply the common convolution. Its image belongs to $D_0\cap W_2$ and has nonzero image modulo $W_1$. Hence
$$
          \dim(D_0\cap W_1)<\dim(D_0\cap W_2).
$$
Strict inclusions in any chain are bounded in number by $\dim D_0$. This proves the claimed finite length. The argument in [HC.finiteLength_of_acc](../../../CombUnipotent/Howe/AlgebraicCriterion.lean) allows a uniform positive rescaling of the compact axes. The normalization here uses $-\operatorname{tr}$ on the given defining matrix space.

## CLF4. Application to the auxiliary fibre

Take the whole compact space $\mathcal I$ from [C3](compact.md#c3-compact-finite-normalized-sections) with the varying action $\pi_z$ from [C4](compact.md#c4-computing-the-symbol). Let $\mathcal O=\mathbf C[z]_{(z)}$ and $B=\mathcal I\otimes\mathcal O$. Let $A$ be the $\mathcal O$-linear span in $B$ of the image of the finite lattice $L^0$ at $(1,z)$ in [C6](compact.md#c6-finite-generation-at-a-possibly-singular-parameter). We repeat the two finiteness checks because they concern different rings.

* The chosen finite compact spans generating $L^0$ map to generators of $A$ over $U(\mathfrak g)\otimes\mathcal O$. Indeed the scaled Lie operators evaluate to the derivatives $\pi_z(X)$, and every coefficient is allowed in $\mathcal O$. This ring is left Noetherian by the word filtration and [B2](cycles.md#b2-good-filtrations-and-the-symbol-module). Hence $A$ is Noetherian, and $W=A/zA$ has the ascending chain condition for pair submodules.
* For every type $\tau$, $B_\tau$ is finite free by C3. Projection onto its full isotype preserves $A$ by finite translate spans. Its image is $A_\tau=A\cap B_\tau$. Each submodule of $\mathcal O^d$ is free of rank at most $d$. Project to the first coordinate, and if its image is nonzero lift a generator of that ideal and split off its span. Proceed with the kernel in the remaining coordinates. The generator exists because every nonzero element of $\mathcal O$ is a unit times a power of $z$, and a least exponent occurs. In particular $W_\tau=A_\tau/zA_\tau$ is finite dimensional. Compact covariance, the compact differential and regularity descend from $A$ since $z$ is central and the twist is trivial on the compact Levi. This gives the remaining hypotheses of CLF1 **on $W$**.

For each type the homogeneous columns from C6 give a square minor nonzero at $(0,1)$. With $d$ the sum of the column degrees minus the sum of the row shifts, its determinant has the form $\sum_{j=0}^d c_j t^{d-j}s^j$ with $c_d\ne0$. The same determinant at $(1,z)$ is a nonzero polynomial. Multiply by the adjugate and divide by its unit part to get $z^{b_\tau} B_\tau\subset A_\tau$ for some $b_\tau\ge0$. The empty block has exponent zero.

Now use CLF3 to see that the submodules $W_j=((A\cap z^j B)+zA)/zA$ stabilize. For $j>b_\tau$ the $\tau$ part vanishes, since $z^jB_\tau\subset zA_\tau$. Thus the stable member has zero compact projections and is zero by local finiteness. Choose $j\ge1$ at this stage. For any $b\in B$ an exponent $m$ with $z^m b\in A$ exists by taking a maximum over its **finite** compact support. If $m\ge j$, then $z^m b\in zA$ and cancellation in $B$ lowers $m$ by one. We get
$$
                            z^{j-1} B\subset A .
$$
Multiplication by this power is an injective module map $B\to A$. Hence $B$ is finitely generated, and so is $B/zB=\mathcal I$ with the prescribed action $\pi_0$. It has finite compact multiplicities by C3, so CLF1–CLF3 apply once more. Alternatively $B/zB$ is a subquotient of $A/z^j A$ by multiplication by $z^{j-1}$, since $z^j A\subset z^jB\subset z^{j-1}B\subset A$. The finite filtration of $A/z^j A$ has factors $W$ by cancellation. This proves finite length including at a reducibility point. Nothing here identifies $A/zA$ with its image in $B/zB$.
