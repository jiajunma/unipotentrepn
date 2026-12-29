# Integral pairings for a unitary step

[AC companion](README.md) · [#409](https://github.com/jiajunma/unipotentrepn/issues/409) · [#407](https://github.com/jiajunma/unipotentrepn/issues/407) · [#410](https://github.com/jiajunma/unipotentrepn/issues/410) · [JAMS pp. 90–92](https://doi.org/10.1090/jams/1082) · [A08](../../../../papers/BMSZ_correction.tex#L83)

We prove convergence and positivity for every step in the corrected unitary recursion. The needed estimates hold when successive column heights are equal. We will also integrate absolute values before either of the two successive quotients has been taken. In this chapter and the next all inner products are linear in the first argument, all group integrals use positive Haar measures, and the compact group used for averaging has mass one.

## AP1. The groups, seminorms and radial measure

Write $W,V$ for the smaller and larger Hermitian spaces, of dimensions $n$ and $N=n+k$. Use the Hom oscillator and the actual sheets of [AH1](hom.md#ah1-the-convention-including-both-compact-groups). Write $G_W,G_V$ for the real groups, $a,b$ for their real ranks, equal to the minima of the two signature entries. Cartan parameters in the two groups will be
$$
  u_1\ge\cdots\ge u_a\ge0,\qquad
  v_1\ge\cdots\ge v_b\ge0 .
$$
An empty sum is zero. Set $u_1=0$ or $v_1=0$ when using the maximum of an empty list.

On $W$ a positive polar factor is the exponential of a Hermitian matrix anti-commuting with $S_W$, since $S_W(g^\dagger g)S_W=(g^\dagger g)^{-1}$. Apply singular value decomposition to its off-diagonal block. The polar factor is thus compact conjugate to the product of real two-by-two hyperbolic rotations with parameters $u_i$. Equivalently diagonalize the positive square of that block and normalize the nonzero images. On the standard space the logarithmic singular values are the $u_i$, their negatives and zeros. This gives the compact, radial, compact decomposition and its lift to the two sheets.

We need just the following upper estimate on nonnegative integrals for the smaller group, and its counterpart on the larger group. A bound uniform in the two compact factors can be integrated against a constant times
$$
       \exp\left(2\sum_{i=1}^a(n-2i+1)u_i\right)\,du .
 \tag{39}
$$
Here are details. Haar density may be taken to be a constant multiple of the absolute volume form from a basis at the identity by left translation. The real determinant of the adjoint has modulus one since complexification gives conjugation on a full matrix algebra. Hence this density is right invariant and invariant under inversion. On the double cover choose the pullback, up to a constant. The following calculation also constructs the compact densities used in the decomposition.

Let $\mathfrak a$ be the real span of the logarithms of the displayed rotations. In a basis diagonalizing them, the nonzero positive weights in the matrix Lie algebra, with real multiplicity as read after complexification, are
$$
 \begin{array}{c|c}
     u_i-u_j,\ u_i+u_j\quad (i<j)&2\text{ each}\\
     2u_i&1\\
     u_i&2(n-2a).
 \end{array}
$$
Indeed subtract the listed logarithmic singular values on matrix entries, counting the zero slots. The spaces for a weight and its negative are exchanged by the Cartan involution $\theta$. The zero space in the noncompact real algebra is precisely $\mathfrak a$, by the same diagonal basis or the off-diagonal block calculation with distinct positive $u_i$. The compact zero space is the Lie algebra of the compact centralizer $C$ of all the rotations.

Take the first compact variable modulo $C$ on the right. Use finitely many relatively compact local sections covering the quotient. They can be obtained by multiplying exponentials on a complement to $\operatorname{Lie}C$ with $C$ near the identity and translating the resulting inverse-function charts. The second variable ranges over the full compact group. In the product map, transport the differential back by translations and the second compact adjoint. The second compact directions fill the compact Lie algebra and the radial ones fill $\mathfrak a$. From the first compact tangent representative $Z+\theta Z$ of positive weight $\alpha$ in the paired spaces, the remaining projection is $-\sinh(\alpha(u))(Z-\theta Z)$. The determinant is therefore bounded by a chart constant times the product of those hyperbolic sines to the stated multiplicities. The exponent obtained by replacing each by $\exp\alpha(u)$ is exactly (39).

For the change of variables one needs no assertion on the number of regular preimages. On the strict chamber the map is a local diffeomorphism. Use a countable subcover of inverse charts and partition their domain into disjoint measurable pieces to integrate with multiplicities, which dominate one on the image. The walls have image of measure zero by the lower dimension in these equal-dimensional parameter charts. On compact boxes a smooth map is Lipschitz, and covering a lower-dimensional box by cubes of side $\delta$ gives image volume tending to zero. This proves (39), also when the original group is compact.

## AP2. A joint oscillator estimate

Write $\omega_{V,W}$ on the Schwartz space $\mathcal S$ of a real Lagrangian, with its ordinary Hilbert norm. For $h\in G_W$, $g\in G_V$ there exists a continuous Schwartz seminorm $P$ such that
$$
 \left|(\omega_{V,W}(g,h)\phi,\psi)\right|
 \le P(\phi)P(\psi)
 \exp\left(-N\sum_i u_i-n\sum_j v_j+
                    2\sum_{i,j}\min(u_i,v_j)\right).
 \tag{40}
$$

To prove it, let $s$ range over all $N$ signed singular logarithms of $g$ and $t$ over all $n$ of $h$. On complex Hom the logarithms are $s-t$, since the action on the right is inverse. Each occurs twice over the reals. With the compatible positive metric from the sign decomposition in AH1 the transformation is symplectic up to the fixed choice of scale on the coordinates, and the logarithms come in opposite pairs. A positive symplectic matrix $P_0$ satisfies $P_0 J=J P_0^{-1}$ for the compatible complex structure $J$. Thus its expanding eigenvectors can be taken orthonormal with contracting partners given by $J$, and in the neutral part choose pairs successively by perpendicular complements. The polar factors are symplectic by the same identity for the square root. Hence the whole transformation is a product of two orthogonal symplectic matrices and a diagonal squeeze with position expansions $e^{w_j}\ge1$ and momentum contractions $e^{-w_j}$.

On Schwartz functions this squeeze acts, up to a unit scalar, by
$$
        \phi(x)\ \longmapsto\ e^{-\sum w_j/2}\,
                      \phi((e^{-w_j}x_j)_j).
$$
One may interchange position and momentum by the two compact factors to choose this order. The formula is checked on translations and modulations and by preserving the Hilbert norm, with scalar uniqueness as in [the Heisenberg realization](../../../CombUnipotent/Analysis/HeisenbergWeylInverse.lean). Compact lifts act uniformly on the $L^1$ and supremum seminorms, in the sense that their suprema on translates are continuous Schwartz seminorms. This follows from joint continuity of the oscillator action and a finite compact subcover. It can also be seen by controlling finitely many weighted $L^2$ derivatives using covariance of the position and momentum letters, Cauchy–Schwarz for $L^1$ and Fourier inversion for supremum. Pair the first supremum with the second $L^1$ norm. The sum $\sum w_j$ is $\sum_{s,t}|s-t|$ by real doubling and the opposite pairs. For a pair of positive parameters the four terms give $4\max(u_i,v_j)$. The remaining terms involve a zero parameter. This proves (40). At an empty tensor space it reduces to the norm on a line, with no loss from the two sheets.

For later use the smooth action on Schwartz space is of moderate growth. An $L^2$ seminorm given by a word of length $j$ in positions and derivatives changes by a sum of words of the same length with coefficients polynomially bounded in the matrices and their inverses, by Heisenberg covariance. Such seminorms generate the Schwartz topology by the preceding supremum estimate applied to weighted derivatives, with the converse by integration against inverse polynomial weights. Thus one obtains a common polynomial growth exponent for each fixed seminorm. Lie derivatives are finite quadratic words. These facts also prove continuity of the estimates on the completed projective tensor products below.

## AP3. Propagation with the exact margin

Use a smooth Fréchet input $\sigma$ on $G_W$ with continuous invariant positive Hermitian form and assume its coefficients satisfy
$$
  |(\sigma(h)w,w')|\ \le\
   P_0(w)P_0(w')(1+u_1)^D
   \exp\left(-\sum_i(n-2i+2-k')u_i\right)
 \tag{41}
$$
for a continuous seminorm $P_0$, $D\ge0$ and $0\le k'\le k$. On a history $k'$ is the previous column, and at the zero-dimensional seed take $k'=0$. Allow a zero module. We do not require every exponent in (41) to be positive.

On the tensor space $\mathcal S\widehat\otimes \sigma$ define
$$
     B_g(\phi\otimes w,\psi\otimes w')=
       \int_{G_W}(\omega_{V,W}(g,h)\phi,\psi)
                         (\sigma(h)w,w')\,dh .
 \tag{42}
$$
Multiply (39), (40) and (41). After the factor $e^{-n\sum_j v_j}$ the exponent for each $u_i$ is
$$
      -(k-k'+2i)u_i +2\sum_j\min(u_i,v_j).
$$
Put $R=v_1$ with the empty convention. The sum of minima is at most $i\min(u_i,R)+\sum_{j>i}v_j$, including $i>b$. This leaves at least $2i(u_i-R)_+$ in the negative exponent at infinity. Discard the additional $(k-k')u_i$. Integrating over the whole positive orthant costs only a polynomial in $1+R$. For example dominate $(1+u_1)^D$ by the product of the individual factors, split each integral at $R$ and integrate the remaining polynomial against the exponential tail after translation. Since $\sum_i\sum_{j>i}v_j\le \sum_j(j-1)v_j$, the result, even for the **integral of the absolute value**, is bounded by the input seminorm products times
$$
       C(1+v_1)^{D'}\exp\left(-\sum_j(N-2j+2-k)v_j\right).
 \tag{43}
$$
This is precisely (41) for the next step with previous column $k$.

The estimate on finite sums uses the projective seminorm of $P\otimes P_0$ in each variable. It extends to the completion, also with absolute values, by the $L^1$ bound. At each point the integrand is a continuous tensor pairing, identifying its pointwise limit with an almost-everywhere representative of the $L^1$ limit. This proves (42) on the actual completed tensor. It gives continuity in $g$ by a common integrable majorant on compact parameter sets, or by continuity of the tensor action.

The form $B_1$ is Hermitian by inversion, separately invariant under both diagonal smaller actions by left and right translation of Haar measure, and invariant for the simultaneous larger action by commutation. It satisfies $B_g(u,v)=B_1(g u,v)$. It therefore annihilates the closed diagonal differences. Its radical is closed and larger-group stable. Denote the Fréchet quotient by that radical by $\mathcal I_V(\sigma)$. The full Hausdorff coinvariants map onto it. The bound (43) descends for the quotient seminorms by taking infima in both variables, which are continuous since the quotient map is open. Smoothness and moderate growth pass to this quotient by the same orbit derivatives and seminorm comparison as in V6. If the form is nonnegative, the quotient has positive definite form even if it is zero.

In particular one may use (43) **before** passing to this quotient. For a third space of dimension $N+k$, multiply the bound for the absolute first integral by its new oscillator bound (40) and (39) for $G_V$. The same calculation with equal successive columns gives an integrable majorant on the product of the two groups for every fixed outside group element, uniform on compact sets. This verifies the exchange of order needed for the doubling calculation.

## AP4. A positive integral of two coefficient matrices

We include a proof of the coefficient case of [He’s matrix positivity theorem](https://arxiv.org/abs/0905.0169). It is useful for avoiding a spectral decomposition of either group representation. Let $G$ be a unimodular matrix group or its finite cover, $\pi,\tau$ continuous unitary Hilbert representations, and $x_i,y_i$ two finite lists of the same length $d$. Suppose all the functions
$$
       f_{ij}(g)=(\pi(g)x_i,x_j),\qquad
       h_{ij}(g)=(\tau(g)y_i,y_j)
$$
are in $L^2(G)$. Then
$$
            \int_G\sum_{i,j} f_{ij}(g) h_{ij}(g)\,dg\ \ge\ 0.
 \tag{44}
$$
The integral is absolute by Cauchy–Schwarz. With the present placement of inner products the second matrix is used as displayed, without another conjugation.

**Preparing one list.** Restrict the representation space $\mathcal H$ to the closed span of all translates of the list $x_i$. Consider the operator
$$
          Tv(g)_i=(v,\pi(g)x_i)
       \quad\text{in }L^2(G)^d
$$
on the domain where this expression is square integrable. It contains the dense translate span by the hypothesis and invariance under inversion. It is injective by continuity and full support of Haar measure. It is closed since Hilbert convergence gives uniform coefficient convergence and $L^2$ convergence gives a subsequence converging almost everywhere. It intertwines $\pi$ with left translations.

For $\varepsilon>0$ let $A_\varepsilon u$ be the unique element of this domain satisfying
$$
   (A_\varepsilon u,w)+\varepsilon(TA_\varepsilon u,Tw)=(u,w)
       \quad\text{for every domain vector }w .
$$
This is the Hilbert representation of a continuous functional in the complete graph norm with weight $\varepsilon$. The equation implies that $A_\varepsilon$ is linear, self-adjoint on $\mathcal H$, injective, commuting with $\pi$, and $\|A_\varepsilon\|\le1$, $\|TA_\varepsilon\|\le\varepsilon^{-1/2}$, by testing against $A_\varepsilon u$ and interchanging two test vectors. Equivalently it minimizes $\|v-u\|^2+\varepsilon\|Tv\|^2$, by expanding the square. Thus $\|TA_\varepsilon u\|\le\|Tu\|$ on the domain.

On that domain $A_\varepsilon$ tends to the identity in the graph norm. To prove it, the range of $A_1$ is dense in that norm since a graph-orthogonal vector to every $A_1 u$ is orthogonal to all $u$ in $\mathcal H$. For $v=A_1 u$ the displayed equation gives
$$
      v-A_\varepsilon v=\varepsilon A_\varepsilon(u-v).
$$
The two bounds above give convergence of this difference in graph norm. Graph contractions then give convergence on the whole domain, including for $A_\varepsilon^2$.

Call a list bounded for integration if the map
$$
       (\phi_i)\longmapsto\sum_i\int_G \phi_i(g)\pi(g)x_i\,dg
$$
on compactly supported continuous functions is bounded for the $L^2(G)^d$ norm. Replacing $x_i$ by $A_\varepsilon x_i$ gives such a list, since its coefficient analysis operator is the bounded $T A_\varepsilon$. Its coefficient matrix converges entrywise in $L^2$ to the original one. Indeed move both $A_\varepsilon$'s onto $x_i$ by self-adjointness and commutation, then use convergence of $T A_\varepsilon^2 x_i$ and inversion. Do this also for the $y$ list. By Cauchy–Schwarz it suffices to prove (44) for the two bounded lists.

**Putting the second list in a regular representation.** The same graph construction for the second cyclic space gives a bounded injective intertwiner $B=T A_1$ into $L^2(G)^d$, now using its own $T,A_1$. It can be made an isometric embedding without changing the representation. Put $D=B^*B$, a positive contraction. A self-adjoint square root commuting with the representation is given by the absolutely norm-convergent series for $\sqrt{1-z}$ at $z=1-D$. Indeed $0\le1-D\le1$ gives norm at most one by Cauchy–Schwarz for its positive form. The absolute values of the nonconstant coefficients sum to one by taking the real argument up to one, since they all have negative sign before taking absolute values. The square identity follows by multiplication of absolutely convergent series. The map $\sqrt D\,v\mapsto Bv$ is an isometry on a dense domain since the orthogonal complement of the range is the kernel of $\sqrt D$, which is zero. It extends to the desired intertwiner. We may therefore regard the second list as vectors $y_i$ in a finite sum of regular representations. Each list continues to be bounded for integration by the isometry.

**The square.** First use compactly supported continuous functions for all components of the $y_i$. For one component, with $\lambda$ the left regular action,
$$
 \begin{aligned}
 &\int_G \sum_{i,j} f_{ij}(g)(\lambda(g)y_i,y_j)\,dg\\
 &\quad=\int_{G^2}\sum_{i,j}
            f_{ij}(t s^{-1})\, y_i(s)\overline{y_j(t)}\,ds\,dt\\
 &\quad=\left\|\sum_i\int_G y_i(s)\pi(s^{-1})x_i\,ds\right\|^2 .
 \end{aligned}
$$
Use $s=g^{-1}t$ and unimodularity, then invariance of the inner product. Sum the squares over components. The polarized right side is continuous on the two $L^2$ lists by boundedness for integration and inversion.

To extend the identity on the left, polarize in the two regular lists, replacing $y_j$ in the second variable by $z_j$. First hold each $z_j$ compactly supported and approximate $y_i$ in $L^2$. The norm of $g\mapsto(\lambda(g)y_i,z_j)$ in $L^2$ is bounded by $\|y_i\|_2\|z_j\|_1$ for one component, by the triangle inequality for the integral and the isometry of $g\mapsto g^{-1}t$. Next hold the actual $y_i$ fixed and approximate $z_j$. Now the same coefficient map is bounded on $z_j$ by boundedness for integration of the $y_i$ list, using the adjoint and complex conjugation. For a finite sum take the full coefficient in this second limit. Compactly supported functions are dense by truncation and smoothing in coordinate charts. The two limits against $f_{ij}$ are justified by Cauchy–Schwarz. Set $z=y$ to obtain (44). This order of approximation avoids a continuity assumption about the product of two arbitrary $L^2$ lists into $L^2$ coefficients.

## AP5. The split for the unitary groups

Choose an orthogonal nondegenerate splitting of $V$ into spaces of dimensions $n,k$, using any $n$ of the signed coordinate lines for the first. On the smaller group the oscillator splits as the tensor of the two oscillators for these summands. In a product of real Lagrangians this follows first for Heisenberg translations and modulations, then for the symmetrized quadratics by direct sum, and finally on the sheets by (15). The polynomial Gaussians factor into products and have dense span in the Schwartz topology by V3. Work on the common determinant double cover on the smaller side if either summand needs it, inflating all ordinary representations and normalizing the lifted measure to push forward to the chosen measure. The two signs multiply to the original smaller oscillator sign since the dimensions add. The coefficient integrand in (42) is unchanged after pushforward. These observations include the two-point cover when $n=0$.

For the first factor (40) at the outside identity gives $C e^{-n\sum_i u_i}$. Its square is integrable by (39), with decay margins $2(2i-1)$. Tensor the second factor with $\sigma$, completing its invariant positive norm. The group acts by continuous unitaries on this completion by density and continuity on the original space. Using (40) and (41), the square of any coefficient on finite tensors in the second factor times (39) is bounded by a constant times a polynomial and
$$
    \exp\left(-2\sum_i(k-k'+1)u_i\right).
$$
The margin is at least two in each variable. Hence both lists for any finite sum of the split tensors satisfy AP4. Equation (44) gives $B_1(z,z)\ge0$ on their span. Continuity from AP3 and density of the span prove the result on the entire completion.

It follows that every $\mathcal I_V(\sigma)$ in the stated range carries the required invariant positive form, and (43) propagates to this quotient. For example, with $k=k'$ and a noncompact smaller group of rank one the joint integral retains the tail $e^{-2(u_1-v_1)_+}$ after the allowed growth in $v$, and the second square has margin two. With $a=0$ all integrations are compact. For the zero-dimensional seeds the matching signs make the smaller integral the original norm times a positive mass. Nonvanishing in general is the separate doubling argument of [#410](https://github.com/jiajunma/unipotentrepn/issues/410).

For [#409](https://github.com/jiajunma/unipotentrepn/issues/409) the declarations proposed are `BMSZ.AC.TypeA.unitary_step_bound` and `unitary_step_positive`. AP4 is independent of all groups in (39) and can be implemented for strongly continuous unitary representations of a unimodular group with the stated coefficient integrability. AP3 and AP5 use only the radial upper measure and elementary scalar tails.
