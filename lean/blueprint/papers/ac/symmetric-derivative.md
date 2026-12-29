# A derivative rank test on symmetric and rectangular matrices

[AC companion](README.md) · [#611](https://github.com/jiajunma/unipotentrepn/issues/611) · [#613](https://github.com/jiajunma/unipotentrepn/issues/613) · [Local differential modules](differential.md) · [Counting v4 Theorem 2.12](https://arxiv.org/abs/2205.05266v4)

The extra unit allowed at the orthogonal block in the real linear count comes from the two local systems on symmetric matrices of positive fixed rank. We prove the needed Fourier bound by a Schur complement of **operators**. We use a word calculation on a single vector. In particular a theorem describing the full Fourier permutation of the local systems is unnecessary.

## RG1. The position and derivative conventions

Use the Weyl algebra with $[\partial_i,x_j]=\delta_{ij}$. For any matrix $Y$ of commuting derivatives, a bound $\operatorname{rk}Y\le l$ on a module means all minors of size $l+1$ act locally nilpotently. This is equivalent to the rank bound on the position support after [exchange](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange), by [DL1](differential.md#dl1-extension-from-an-open). A finite commuting list acting locally nilpotently on a vector kills it by every product of some common length, by counting exponents. Thus we can also use a power of the ideal of minors.

If a nonzero vector in an ordinary simple module has the bound, the module has it. In commuting a constant coefficient operator past polynomial letters every extra term has lower polynomial degree. For products of sufficiently many minor operators this leaves enough untouched factors to kill the original vector. Derivatives commute with all these operators. More precisely if all products of length $h$ kill the vector, length $h+d$ suffices after multiplying by a polynomial of degree $\le d$. The same proof works with a commuting coefficient algebra. For a simple equivariant module use the translates of the vector provided the rank condition is invariant. If a calculation is made in an injection into a localization, local nilpotence on the image of a vector is enough. Clearing a denominator is allowed by polynomial multiplication. We never commute a minor operator through a general **inverse** polynomial using a bound on polynomial degree.

Let $S$ be a symmetric $b$ by $b$ variable. Denote by $D_S$ its symmetric matrix of derivatives with diagonal entries $\partial_{S_{ii}}$ and off-diagonal entries $\tfrac12\partial_{S_{ij}}$, using the same variable for $i<j$ and $j<i$. Thus $D_S\operatorname{tr}(\xi S)=\xi$ for symmetric $\xi$. Let $\mathrm{GL}_b$ act on the points by congruence, with the ordinary pullback action on functions. Consider a simple strongly equivariant module with dense position orbit of rank $t$. Put $k=b-t$. At $\operatorname{diag}(1_t,0_k)$ divide the stabilizer action on the normal-kernel fibre by the determinant of its **normal space** as in [DL3](differential.md#dl3-fibre-over-a-transitive-orbit). The remaining character is $\det^\eta$ on the nonsingular $\mathrm O_t$ factor, $\eta\in\{0,1\}$ for $t>0$. Indeed the other factors are a general linear group and a vector group with zero differential after division, hence act trivially on the fibre by elementary matrices, tori and translations. The orthogonal group with zero differential acts through its determinant, by the reflection argument of [M1](marks.md#m1-why-the-marks-classify-the-lines). A simple fibre is a line by this description and DL3.

The result for $t>0$ is
$$
 \operatorname{rk}D_S\ \le\
        \begin{cases}
          k   &\eta\equiv k\pmod 2,\\
          k+1 &\eta\not\equiv k\pmod 2 .
        \end{cases}
 \tag{RG}
$$
For $t=0$ use the bound $b$. The point case includes $b=0$.

## RG2. A normalized local vector

Partition the matrix at $t$ and invert a pivot after a constant change of basis,
$$
             S=\begin{pmatrix}A&B\\ B^t&C\end{pmatrix},
       \qquad T=C-B^tA^{-1}B,\qquad \det A\ne0 .
$$
The rank-$t$ locus here is $T=0$. There is a nonzero local vector written
$$
                         u_z=(\det A)^z\delta(T),
           \qquad 2z\in\mathbf Z,\quad 2z\equiv\eta\pmod2 .
$$
The notation means that the entries of $T$ kill it, the $B$ derivatives at fixed $A,T$ kill it, and $D_A$ at fixed $B,T$ acts on it by $z A^{-1}$. Ordered derivatives in $T$ act freely. We justify this particular choice of vector.

In the coordinates $(A,B,T)$ take the basis of the top exterior power of the normal space dual to the entries $T$, and the local system from the two choices of $\sqrt{\det A}$ to power $2z$. The latter is the stated determinant character. For a factorization $A=g g^t$, the first $t$ columns of a transporting matrix can be taken as the stack of $g$ above $B^t g^{-t}$. Its top determinant changes by $\det h$ for $h\in\mathrm O_t$. The remaining columns can be the last $k$ coordinate vectors. These frames exist over adjoining square roots of unit pivots by symmetric elimination. The normal determinant has exactly the trace term of (DL2). In the chosen coordinates its basis is the generator $\delta(T)$ with ordinary tangent derivatives killing it. In detail, a pullback field with normal part $b_i\partial_{T_i}$ contributes $-\sum\partial_{T_i} b_i$ to this generator, which is the derivative of normal transport. The sign system is constant on the choice of square root and its displayed section differentiates by the ordinary determinant formula. This gives the prescribed action and fibre on the orbit. By (DL5) the transported normal kernel is that of our module. The derivatives are determined by this action, since congruence fields span the rank-stratum tangents by the displayed frames. Formula (DL1) restores the entire local module. Therefore $u_z$ is available over the pivot chart, also for negative $z$. Equivalently construct it on the square-root charts and descend by the two choices. Pulling back congruence by $h\mapsto h^{-t}$ gives the same calculation.

## RG3. The Schur derivative

On this chart take $\xi=D_T$ as commuting polynomial variables on the free normal derivatives. This is just a rescaling by $1/2$ on the off-diagonal letters. Invert $\det\xi$, which gives an injection by freeness, and use the empty-block convention at $k=0$. In the new coordinates write
$$
                D_S=\begin{pmatrix}P&Q\\ Q^t&\xi\end{pmatrix}.
$$
The chain rule at **fixed $C$** gives
$$
        P=D_A+A^{-1}B\xi B^tA^{-1},\qquad
        Q=\tfrac12\partial_B-A^{-1}B\xi.
$$
On the right, the derivatives keep $T$ fixed. For example $dT=-dB^t A^{-1}B-B^t A^{-1}dB$ for a $B$ variation at fixed $A,C$. Pairing with $\xi$ gives the second formula.

All entries of $P,Q,\xi$ commute with one another, including after inversion of $\det\xi$. Apply the Schur matrix $P-Q\xi^{-1}Q^t$ to functions of $A$ times $\delta(T)$, allowing the powers of RG2. This subspace is preserved, and the answer there is
$$
                  D_A+\tfrac{k}{2}A^{-1}.
 \tag{RG3}
$$
Indeed the product of the two multiplication terms in $Q\xi^{-1}Q^t$ cancels the added multiplication in $P$. A rightmost $B$ derivative gives zero. The remaining term of $Q\xi^{-1}Q^t$ in position $i,j$ is
$$
   -\tfrac12\sum_{\alpha,\beta}(\xi^{-1})_{\alpha\beta}
                           (A^{-1})_{ji}\xi_{\alpha\beta}
                  =-\tfrac k2(A^{-1})_{ji}.
$$
This is the source of the half-integer shift.

Conjugate (RG3) by the determinant power, equivalently apply a polynomial in its entries to $u_z$ by first applying the same polynomial in $D_A$ to $(\det A)^{z+k/2}$ and multiplying the answer by $(\det A)^{-k/2}$. For the first case of (RG) choose $z=-k/2$. Then the whole Schur matrix kills $u_z$. For the second choose $z=-(k+1)/2$. Every two-rowed minor of $D_A$ kills $(\det A)^{-1/2}$. In fact with $G=A^{-1}$ one has
$$
 (D_A)_{ij}(D_A)_{lm}(\det A)^{-1/2}
  = \tfrac14(G_{ij}G_{lm}+G_{il}G_{jm}+G_{im}G_{jl})(\det A)^{-1/2}.
$$
Differentiate the inverse by $dG=-G(dA)G$ and use the half off the diagonal. The right side is symmetric in all four indices.

Ordinary block elimination over the commuting operator ring now proves that all minors of $D_S$ of size $k+1$ or $k+2$, respectively, kill $u_z$. Indeed the left and right unitriangular changes give a block diagonal matrix with blocks (RG3) and $\xi$, where (RG3) denotes the Schur operator on the indicated subspace. Apply elimination with the full Schur operator first, then use its action on $u_z$. The minors expand into multiples of the indicated Schur minors by the exterior-power multiplication rule. The injection into the localized normal-polynomial module gives the conclusion before inversion of $\det\xi$. A power of the **position** pivot brings the nonzero local vector into the original module. By RG1 the possibly higher nilpotence bound on this global vector suffices for (RG). This proves the estimate also at $k=0$. For example on the nonsingular stratum the untwisted line allows only derivative rank zero and the sign allows rank at most one.

## RG4. Pullback to a rectangular frame

Use a symmetric space $M$ of dimension $p$ with form the identity in the chosen basis. On injections $U:\mathbf C^b\to M$ consider a stratum with Gram rank $t$, so $k=b-t$ and $p\ge 2b-t$. Positions are acted on by $\mathrm O(M)\times\mathrm{GL}_b$ through $U\mapsto gUh^{-1}$. For the normal-kernel fibre divided by the normal determinant, write $\alpha,\beta$ for the determinant bits on
$$
                      \mathrm O_t,\qquad \mathrm O_{p-2b+t}.
$$
The first factor acts on the nondegenerate part of the image with the matching basis change on the domain. The second acts on the remaining orthogonal space after completing the $k$ radical vectors to hyperbolic pairs. The other factors of the stabilizer are general linear on those radical vectors and unipotent. Indeed act first on the radical and its dual, then on the perpendicular quotient with the given two blocks. The kernel acts by unitriangular matrices, and its exponential and logarithm on nilpotent matrices are finite. The corresponding characters are therefore trivial after normal division. This also gives a single orbit, using the elementary isometric frames of [DL5](differential.md#dl5-two-changes-of-degrees).

When $t>0$ the derivative matrix $\partial_U$ has the bound (RG) with
$$
                           \eta=\alpha+\beta\pmod2 .
$$
If the second orthogonal group has dimension zero, either value of $\beta$ is available and one may always use the smaller bound. For $t=0$ the rank bound $b$ suffices. This calculation concerns a simple extension or a local vector as in RG2, with extra independent coefficient factors allowed.

To prove the formula twist by $\det_M^\beta$ to remove the second character. This changes no differential operators. The Gram map $S=U^tU$ is smooth on injections in the following explicit sense. Its differential $Z\mapsto U^t Z+Z^tU$ is onto by a right inverse of $U^t$. Use the frame coordinates (DL7) of DL5, with the $k$ radical positions first there, to obtain product coordinates over the symmetric base after adjoining square roots of units. In particular the normal variables $T$ of RG2 pull back to normal variables, with identical normal determinant. The factorization of the stabilizer and (DL5) identify the twisted line with the pullback of the sign $\eta$ on symmetric matrices. One may perform this locally at a pivot by using exactly the section of RG2 evaluated on the Gram matrix. Infinitesimal and fibre actions agree, which determines the tangential operators by (DL2)–(DL5).

For the pulled-back vector, derivatives in any chosen **distinct rows** of $U$ obey the ordinary chain rule
$$
          \partial_{U_{ia}}=2\sum_j U_{ij}(D_S)_{ja}
$$
on pulled-back sections. This follows by differentiating the Gram entries. For a normal derivative the same rule follows by the product law in independent coordinates $T$, so it holds on all iterated derivatives of the symmetric section. In a minor each row occurs just once. Thus no derivative hits any earlier coefficient $U_{ij}$ in the product. Expansion of the minor gives precisely the sum over subsets of columns of the corresponding minors of $U$ times the pulled-back minors of $D_S$, with the overall power of two. Hence the same forbidden minors kill the chosen local vector. Position denominators can again be cleared at the cost of a finite power of the minor ideal.

For the ordinary general linear group on $M$ instead of $\mathrm O(M)$ the whole injection locus is transitive with connected stabilizer. The constant vector on injections has derivative rank zero. Both versions will be used with further variables in [#613](https://github.com/jiajunma/unipotentrepn/issues/613). For [#611](https://github.com/jiajunma/unipotentrepn/issues/611) take `BMSZ.AC.RealLinear.symmetric_derivative_rank` and `gram_rank_bit`. The argument uses no choice of irreducible extension for which a full Fourier correspondence would have to be known.
