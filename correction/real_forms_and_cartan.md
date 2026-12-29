# Real forms, Cartan decomposition, and signs in theta lifting in BMSZ

**Conclusion.** Lemma 4.1 for a single classical space applies unchanged. For a Howe pair, retain the original $J_W,L_W$ as well. Once the bilinear adjoint in (4.10), the invariant central coordinate in (6.3), and $e^{it}$ in §6.1 are fixed, the symplectic form on the Hom space should be $d\,\mathrm{tr}(\phi^*\psi)$, where $d=\dot\epsilon$. The annihilation subspace of the vacuum should be the $-i$ eigenspace of $L_W$. Positive definiteness and unitarity determine these two choices, respectively.

Using the page numbers and numbering of the [published JAMS version](https://doi.org/10.1090/jams/1082) (published online on September 21, 2026), we check the linear algebra, vacuum signs, and diagram markings in the proposed sign corrections below. Lemma 4.1 is on page 22, the three definitions on Hom are on page 24, the polarization and moment maps are on page 25, and the characters are on page 27. We take the differential identity in Lemma 8.23 as a representation-theoretic input.

## 1. What determines the real group and how to choose a Cartan involution

Let $\alpha_1=1,\ \alpha_{-1}=i$. Let $V$ be a finite-dimensional complex vector space and $B$ a nondegenerate complex bilinear form. Following the convention in §4.1 on pages 22–23, Hermitian forms are linear in the first variable.

$$
\begin{gathered}
B(v,u)=\epsilon B(u,v),\qquad J^2=\epsilon d,\qquad L^2=d,\qquad LJ=JL,\\
B(Ju,Jv)=\overline{B(u,v)},\qquad B(Lu,Lv)=B(u,v),\\
h(u,v)=B(Lu,Jv),\qquad h>0.
\end{gathered}
$$

$J$ is antilinear and $L$ is complex linear. These conditions can be treated in two steps.

**Step one, fix $(V,B,J)$.** Let

$$
G_{\mathbb C}=\operatorname{Isom}_{\mathbb C}(B),\qquad
\sigma=\operatorname{Ad}J,\qquad G_0=G_{\mathbb C}^{\sigma}.
$$

$J^2$ is a real scalar, so $\sigma$ is always an antiholomorphic involution. If $J^2=1$, one can consider the real bilinear form on $V^J$. If $J^2=-1$, then $V^J=0$. In this case $J$ gives a quaternionic structure, and the real forms are still obtained by taking the fixed points of $\sigma$ on the group and Lie algebra.

These three data alone give a generally indefinite Hermitian form

$$
H(u,v)=\alpha_d B(u,Jv).
$$

Indeed, $\overline{B(v,Ju)}=d B(u,Jv)$ and $d\overline{\alpha_d}=\alpha_d$. By the nondegeneracy of $B$, $G_0=G_{\mathbb C}\cap U(H)$. No maximal compact subgroup has yet been chosen.

**Step two, choose $L$, or equivalently a compatible grading.** Set

$$
 S=\alpha_d^{-1} L,\qquad V_\pm=\ker(S\mp 1).
$$

Then

$$
 S^2=1,\quad JS=dSJ,\quad B(Su,Sv)=d B(u,v),\qquad h(u,v)=H(Su,v).
$$

$S$ preserves $H$. The two blocks are $H$-orthogonal, and $H$ is positive definite on $V_+$ and negative definite on $V_-$. Thus $(p,q)=(\dim_{\mathbb C}V_+,\dim_{\mathbb C}V_-)$ is precisely the signature of $H$. When $d=-1$, $V_\pm$ are the $\pm i$ eigenspaces of the original $L$, and $J$ interchanges the two blocks, so $p=q$. When $d=1,\epsilon=-1$, $J$ squares to $-1$ on each block, so $p,q$ are both even. When $d=-1$, $S$ is an anti-isometry of $B$ and cannot be substituted directly into formulas requiring $L$ to preserve $B$.

### How to choose $L$ for a given real form

Choose any positive definite Hermitian form $h_0$ and replace it by $h_0(u,v)+\overline{h_0(Ju,Jv)}$ to make $J$ antiunitary. Write $H(u,v)=h_0(Du,v)$. Then $D$ is invertible and self-adjoint. From $H(Ju,Jv)=d\overline{H(u,v)}$ we obtain $DJ=dJD$. Taking $S=+1,-1$ on the positive and negative spectral subspaces of $D$, respectively, gives

$$
 SJ=dJS,\qquad H(Su,v)=h_0(|D|u,v),\qquad L=\alpha_d S.
$$

Since $S$ preserves $H$, the preceding formulas give $B(Su,Sv)=dB(u,v)$. Thus $L$ preserves $B$, commutes with $J$, and satisfies the positive definiteness condition. This construction applies to any given $(B,J)$.

### A set of standard models that can be checked directly

Let $\kappa v=\bar v$, $B(u,v)=u^{\mathsf t}Fv$, and write

$$
D_{p,q}=\operatorname{diag}(I_p,-I_q),\quad
R_n=\begin{pmatrix}0&I_n\\-I_n&0\end{pmatrix},\quad
Q=\operatorname{diag}(R_{p/2},R_{q/2}).
$$

In the table, $D=D_{p,q}$, and we use $p=q=n$ when the dimensions are equal. $K_0$ is a maximal compact subgroup of the linear real group $G_0$.

| Type | $(\epsilon,d)$ | $F$ | $J$ | $L$ | $G_0$ | $K_0$ |
|---|---|---|---|---|---|---|
| $B,D$ | $(+,+)$ | $D$ | $\kappa$ | $D$ | $\mathrm O(p,q)$ | $\mathrm O(p)\times\mathrm O(q)$ |
| $C,\widetilde C$ | $(-,-)$ | $R_n$ | $\kappa$ | $R_n$ | $\mathrm{Sp}_{2n}(\mathbb R)$ | $\mathrm U(n)$ |
| $C^*$ | $(-,+)$ | $DQ$ | $-Q\kappa$ | $D$ | $\mathrm{Sp}(p/2,q/2)$ | $\mathrm{Sp}(p/2)\times\mathrm{Sp}(q/2)$ |
| $D^*$ | $(+,-)$ | $I_{2n}$ | $R_n\kappa$ | $R_n$ | $\mathrm O^*(2n)$ | $\mathrm U(n)$ |

All four rows have $h(u,v)=u^{\mathsf t}\bar v$. The parity of $p+q$ distinguishes $B,D$. Following the table of groups in §2.1 on page 4, we use the full orthogonal group here and retain determinant twists and the component groups of stabilizers. For $\widetilde C$, we further take the metaplectic double cover at the group level.

**Uniqueness for a given signature.** Let $T=L^{-1}J$. Then $h(u,v)=B(u,Tv)$, $T$ is antiunitary, $T^2=\epsilon$, and $TL=LT$. One can recover $B,J$ from $h,T,L$. When $d=1$, $T$ preserves both blocks. On each block choose a $T$-fixed orthonormal basis or a basis of quaternionic pairs according as $\epsilon=1,-1$. When $d=-1$, choose any unitary basis of $V_+$ and take its image under $T$ as a basis of $V_-$. This gives an isomorphism between quadruples of the same signature. Once $(B,J)$ is fixed, any two compatible choices of $L$ are therefore conjugate under $G_0$. There are generally many choices of this isomorphism.

## 2. Why this is precisely the Cartan decomposition

Write $*$ for the bilinear adjoint with respect to $B$ and $\dagger$ for the Hermitian adjoint with respect to the positive definite form $h$. For complex linear operators on $V$,

$$
A^\dagger=T^{-1}A^*T,\qquad
\theta=\operatorname{Ad}L=\operatorname{Ad}S,\qquad
\sigma\theta=\theta\sigma=\operatorname{Ad}T.
$$

$T^2=\epsilon$ is a scalar. In $G_{\mathbb C}$ we have $g^*=g^{-1}$, and in $\mathfrak g=\operatorname{Lie}(G_{\mathbb C})$ we have $X^*=-X$. Hence

$$
(\sigma\theta)(g)=(g^\dagger)^{-1},\qquad
(\sigma\theta)(X)=-X^\dagger.
$$

This is conjugation with respect to the compact real form. **Only after restricting to real points** can we write $\theta(g)=(g^\dagger)^{-1}$ and $\theta(X)=-X^\dagger$. In particular, $K_0=G_0^\theta=G_0\cap U(h)$.

**Why does examining the Cartan involution alone fail to detect the sign error?** $\operatorname{Ad}(-L)=\operatorname{Ad}(L)$, yet reversing the sign of $L$ alone with $B,J$ fixed makes $h$ negative definite. If we simultaneously replace $B,L$ by $-B,-L$ as in (6.1), both the positive definite form and the Cartan involution remain unchanged, and the labeled positive and negative eigenspaces interchange. The polarization on Hom and the determinant characters require knowing exactly which eigenspace is involved.

### Complexification and the real Lie algebra

$$
\begin{aligned}
\mathfrak g&=\{X:X^*=-X\}=\mathfrak k\oplus\mathfrak p,\\
\mathfrak k&=\{X\in\mathfrak g:SX=XS\},\qquad
\mathfrak p=\{X\in\mathfrak g:SX=-XS\},\\
\mathfrak g_0&=\mathfrak g^\sigma=\mathfrak k_0\oplus\mathfrak p_0,\qquad
\mathfrak k_0=\mathfrak k^\sigma,\quad\mathfrak p_0=\mathfrak p^\sigma.
\end{aligned}
$$

The projections are $(1\pm\theta)/2$, and the grading of the bracket follows from preservation of the bracket by $\theta$. $\mathfrak k_0$ is the skew-adjoint part of the real points, and $\mathfrak p_0$ is the self-adjoint part. $\theta$ preserves $\mathrm{tr}(XY)$, so the two blocks are orthogonal. Moreover, $\mathfrak g$ is closed under $\dagger$, and every nonzero $X$ satisfies $\mathrm{tr}(XX^\dagger)>0$, so the trace pairing is nondegenerate. This proves $\mathfrak p=\mathfrak k^\perp$ in §4.1 on pages 22–23 and explains $\mathfrak p^*\simeq\mathfrak p$. On the real points, $-\mathrm{tr}(X\theta X)>0$ holds for every nonzero $X$.

**Geometrically, two spaces must be distinguished.** The matrices in $\mathfrak p_0$ are self-adjoint, so zero is the only nilpotent element. The nonzero nilpotent orbits in §9 are $K_{\mathbb C}$-orbits in the complex space $\mathfrak p$. Taking $\mathfrak p_0$ as the codomain of (4.13) already fails in the rank-one example. Relating these complex orbits to real group orbits in $i\mathfrak g_0$ additionally requires the Kostant–Sekiguchi correspondence.

Let $U=V_+$ and $Z=V_-$. The following table gives the linear model $K_{0,\mathbb C}=G_{\mathbb C}^\theta$ and its complex representation $\mathfrak p$.

| Type | $K_{0,\mathbb C}$ | $\mathfrak p$ |
|---|---|---|
| $B,D$ | $\mathrm O(U)\times\mathrm O(Z)$ | $U\otimes Z$ |
| $C^*$ | $\mathrm{Sp}(U)\times\mathrm{Sp}(Z)$ | $U\otimes Z$ |
| $C,\widetilde C$ | $\mathrm{GL}(U)$ | $\operatorname{Sym}^2 U\oplus\operatorname{Sym}^2 U^*$ |
| $D^*$ | $\mathrm{GL}(U)$ | $\bigwedge^2 U\oplus\bigwedge^2 U^*$ |

When $d=1$, the two blocks are $B$-orthogonal and nondegenerate, and either off-diagonal block determines the other. When $d=-1$, the two blocks are totally isotropic and paired dually by $B$, with $Z\simeq U^*$. Each off-diagonal block satisfies a symmetry or skew-symmetry condition. For $\widetilde C$, the actual $K_{\mathbb C}$ is $\{(a,z):a\in\mathrm{GL}(U),\ z^2=\det a\}$. Its action on $\mathfrak p$ factors through the linear group, and genuine characters require retaining $z$.

### Global decomposition of the real group

Section §6.2 on page 34 uses $G_0=K_0\exp\mathfrak p_0$. For $g\in G_0$, let

$$
 A=g^\dagger g,\qquad X=\tfrac12\log A,\qquad k=g\exp(-X).
$$

$A=\theta(g)^{-1}g\in G_0$ is a positive definite self-adjoint operator. Every eigenvalue $\lambda$ is a positive real number, so $J$ preserves its eigenspace. If $u,v$ have eigenvalues $\lambda,\mu$, respectively, then $B(u,v)=\lambda\mu B(u,v)$. Thus the pairing can be nonzero only when $\lambda\mu=1$, in which case $\log\lambda+\log\mu=0$. This directly proves $XJ=JX$ and $X^*=-X$. Moreover, $X^\dagger=X$, so $X\in\mathfrak p_0$ and $k^\dagger k=1$, that is, $k\in K_0$.

The decomposition is unique by $g^\dagger g=\exp(2X)$ and the uniqueness of the self-adjoint logarithm of a positive definite matrix. $K_0$ is a closed subgroup of the unitary group and hence compact. Any compact subgroup containing $K_0$ and $g$ must contain all $\exp(mX)$, $m\in\mathbb Z$. Boundedness forces $X=0$, so $K_0$ is maximal compact. The argument also applies to the disconnected group $\mathrm O(p,q)$. On the double cover, first decompose the projection and then lift along the exponential map. The covering kernel is already contained in the full inverse image $K$ of $K_0$.

## 3. Two independent signs on the Hom space

In what follows, $s$ is the target of the theta lift and $s'$ is the source. Following §4.2 on page 24, write $W=\operatorname{Hom}_{\mathbb C}(V,V')$, $\epsilon'=-\epsilon,\ d'=-d$. Note that the Hom arrow points in the opposite direction to the lift arrow. Retain

$$
 B'(\phi u,v')=B(u,\phi^*v'),\qquad
 J_W\phi=J'\phi J^{-1},\qquad L_W\phi=dL'\phi L^{-1}.
$$

$J_W^2=1,\ L_W^2=-1,\ J_W L_W=L_W J_W$, so $W^{J_W}$ is always a real vector space. $\phi^*$ depends complex linearly on $\phi$, and the opposite symmetries of the forms on the two sides give $(\phi^*)^*=-\phi$.

### Positive definiteness determines the symplectic form

Write $\Omega_0(\phi,\psi)=\operatorname{tr}(\phi^*\psi)$. From $T=L^{-1}J$ and $T'=(L')^{-1}J'$ we obtain $\phi^\dagger=T^{-1}\phi^*T'$. Using also the fact that $L_W$ preserves $\Omega_0$, we have

$$
\begin{aligned}
\Omega_0(L_W\phi,J_W\psi)
 &= d\,\operatorname{tr}(\phi^*T'\psi T^{-1})\\
 &= d\,\overline{\operatorname{tr}(\phi^\dagger\psi)}
  = d\,\operatorname{tr}(\psi^\dagger\phi).
\end{aligned}
$$

The complex conjugation in the second step comes from the antilinearity of $T$. When $d=-1$ and $W\ne0$, the original formula gives a negative definite form. Hence take

$$
\boxed{\ \Omega(\phi,\psi)=d\,\operatorname{tr}(\phi^*\psi)\ },\qquad
\Omega(L_W\phi,J_W\psi)=\operatorname{tr}(\psi^\dagger\phi).
$$

There is also an independent check. Equation (6.3) on page 33 interchanges the two sides and replaces $(B',J',L')$ by $(-B',J',-L')$. Under this identification the map is precisely $\phi\mapsto\phi^*$, and the adjoint in the reverse direction becomes $\phi$. The bare trace in the reverse direction is $\mathrm{tr}(\phi\psi^*)=-\mathrm{tr}(\phi^*\psi)$. The sign of $d$ also reverses in the reverse direction, so only after the correction can (6.3) preserve the central coordinate $t$. Removing only $d$ from $L_W$ restores positive definiteness but still fails to make the bare trace invariant under (6.3).

### Unitarity determines the polarization

Use the Heisenberg group multiplication of §6.1, with central term $t+t'+\Omega(u,v)$ and central character $e^{it}$. Take a nonzero $u\in W^{J_W}$ and let $x=u-iL_Wu$. Then $L_Wx=ix$. Set $A=\mathrm d\omega(x)$. On the common smooth vectors we have

$$
 \mathrm d\omega(J_Wx)=-A^\dagger,\qquad
 [A,-A^\dagger]=2i\Omega(x,J_Wx)\operatorname{id}
 =4\Omega(L_Wu,u)\operatorname{id}>0.
$$

If $Av=0$, taking the inner product gives $-\|A^\dagger v\|^2=4\Omega(L_Wu,u)\|v\|^2$, so $v=0$. The $+i$ eigenspace cannot annihilate the vacuum. The annihilation and creation spaces of the standard Fock model are, respectively,

$$
 \boxed{\mathcal X=\ker(L_W+i),\qquad \mathcal Y=\ker(L_W-i)}.
$$

When $W\ne 0$, the original formula is positive definite for $d=1$, but the $+i$ eigenspace conflicts with the vacuum condition. When $d=-1$, the original minus sign interchanges creation and annihilation and still violates Lemma 4.1. To retain the bare trace as the coordinate, the corrected central character should be written as $e^{idt}$. Fixing both the bare trace and $e^{it}$ changes certain specific lifts.

## 4. A grading that explains both polarization and descent

Since $\alpha_d\alpha_{-d}=i$, expressing the original $L_W$ in terms of $S=\alpha_d^{-1}L,\ S'=\alpha_{-d}^{-1}L'$ gives

$$
 L_W\phi=iS'\phi S,\qquad
 \boxed{\phi\in\mathcal X\iff S'\phi=-\phi S\iff S\phi^*=\phi^*S'}.
$$

The last step uses $S^*=dS$ and $(S')^*=-dS'$. Thus **$\phi$ interchanges the positive and negative blocks, and $\phi^*$ preserves them**. Returning to the original notation gives the corrected (4.12),

$$
 \phi L=i d L'\phi,\qquad L\phi^*=-i d\phi^* L'.
$$

Both composites $e=\phi^*\phi$ and $e'=\phi\phi^*$ interchange the positive and negative blocks, and $(\phi^*)^*=-\phi$ shows that both are skew-adjoint with respect to the bilinear forms. Hence $e\in\mathfrak p,\ e'\in\mathfrak p'$, and the algebraic maps in (4.13) can be retained. **Checking this alone cannot determine the signs**, since on $\mathcal Y$ the map $\phi$ preserves the grading and $\phi^*$ reverses it, and both composites still lie in the respective $\mathfrak p$ spaces.

There are two further immediate consequences. In Lemma 4.3 on page 26, $\phi^*$ sends the $\lambda$ eigenspace of $L'$ to the $-id\lambda$ eigenspace of $L$. In Lemma 8.21 on page 58, one should take $b\mapsto i L_W b$, which acts by $+1$ on $\mathcal X$.

### Reading the signed diagram directly from the kernel ends of Jordan chains

For nilpotent $e\in\mathfrak p$, use

$$
 P_j(e)=\frac{\ker e\cap\operatorname{im}e^{j-1}}
                   {\ker e\cap\operatorname{im}e^j},\qquad j\ge 1.
$$

Each chain of length exactly $j$ contributes one vector at its kernel end here. Since $Se=-eS$, both the numerator and denominator are graded. With the conventions for $\mathring X$ and $\mathrm{St}_j$ in §9.1–9.2 on pages 59–62, we have

$$
 \mathscr O(j)=(\dim P_j(e)_+,\dim P_j(e)_-).
$$

Checking this requires tracking a phase. Let $t=(-1)^{j-1}$. In the standard two-dimensional representation, $\ker\mathring X$ is spanned by $(1,i)^{\mathsf t}$, an eigenvector of $R_1$ with eigenvalue $i$. On $\mathrm{St}_j$, the eigenvalue of $L_{\mathrm{St}_j}$ at the kernel end is $(-1)^{\lfloor(j-1)/2\rfloor}i^{j-1}=\alpha_t$. On the multiplicity space, $L$ squares to $dt$. Thus $S$ on $P_j(e)$ equals the grading operator of the multiplicity space multiplied by $\alpha_t\alpha_{dt}/\alpha_d$. This factor is $-1$ only when $d=1$ and $j$ is even, in which case $dt=-1$ and the two blocks have equal dimensions, so the graded dimensions still agree with the original text.

### Why (9.13) preserves the order of the two columns

Suppose $\operatorname{im}\phi$ is nondegenerate. The orthogonal decomposition and $\ker\phi=\ker e$ give

$$
 V'=\operatorname{im}\phi\oplus\ker\phi^*,\qquad
 \phi^*:\operatorname{im}\phi\xrightarrow{\sim}\operatorname{im}e.
$$

This isomorphism preserves the grading and intertwines the nilpotent operators by $\phi^*e'=e\phi^*$. Thus

$$
 P_j(e'|_{\operatorname{im}\phi})
 \simeq P_j(e|_{\operatorname{im}e})=P_{j+1}(e).
$$

The last equality follows directly from the definition of the quotient space. On $\ker\phi^*$ we have $e'=0$, which adds only blocks of length $1$. This gives precisely the descent in (9.13) and Lemma 9.2. Using the other polarization by mistake would make the above isomorphism interchange the two columns.

Conversely, on $V/\ker e$ take $B_Q([u],[v])=B(u,ev)$ and $S_Q[u]=[-Su]$. The former is nondegenerate and $-\epsilon$-symmetric, the latter has multiplier $-d$ with respect to $B_Q$, and the map $[u]\mapsto eu$ is a grading-preserving isomorphism onto $\operatorname{im}e$. Thus the graded dimensions of this quotient give precisely the signature of the naive descent. A grading-preserving isometric embedding into $V'$ exists exactly when both remainders in (9.14) are nonnegative. If $d'=1$, it suffices to embed each block into a nondegenerate complex bilinear space of the same type. If $d'=-1$, it suffices to choose a basis on one side and the dual basis on the other. The map $\phi$ obtained by composing the quotient map with the embedding satisfies $\phi^*\phi=e$ and belongs to $\mathcal X$. This is a problem in complex geometry, so there is no need to require $\phi$ to intertwine $J,J'$.

**Another independent minor issue.** After (9.1), §9.1 on page 60 states that the first three conditions already imply the Hermitian property. Assuming only $\mathfrak{sl}_2$-invariance of the complex bilinear form still allows multiplication by an arbitrary complex scalar. Taking $j=1$ and $B(u,v)=iuv,\ J=\kappa,\ L=1$ gives a counterexample. One can add $B(Ju,Jv)=\overline{B(u,v)}$ or simply retain the positive definite normalization in the fourth condition. Explicitly, let $m=j-1$, take $B_2(u,v)=u^{\mathsf t}R_1v$, and restrict $(-1)^{\lfloor m/2\rfloor} B_2^{\otimes m}$ to symmetric tensors. This sign cancels the sign of $L_{\mathrm{St}_j}$, directly yielding a positive definite form. No change to $J_{\mathrm{St}_j},L_{\mathrm{St}_j}$ is needed here.

## 5. From the vacuum character to the marked diagram

By the grading formula,

$$
 \mathcal X=\operatorname{Hom}(V_+,V'_-)\oplus\operatorname{Hom}(V_-,V'_+).
$$

The action is $(g,g')\phi=g'\phi g^{-1}$. On the side with $d=-1$, $\det_{-i}=\det_i^{-1}$. Using the Lie algebra character identity $\zeta^2=(\det\mathcal X)^{-1}$ in Lemma 8.23 on page 59 gives the following table. The trivial character on a disconnected orthogonal factor remains a separately specified normalization and cannot be uniquely determined by the differential.

| Side with the $\mathrm{GL}$ block | $\det\mathcal X$ on that side | $\zeta$ on that side |
|---|---|---|
| $d=-1$, target $s$ | $\det_i^{\,p'-q'}$ | $\det_i^{-(p'-q')/2}$ |
| $d=1$, source $s'$ | $\det_i^{\,q-p}$ | $\det_i^{(p-q)/2}$ |

Interpret half-integral powers using the genuine square root in (4.7). Compared with §4.3 on page 27, only the nontrivial exponent on the target side changes sign. For ordinary type $C$, the relation $\mathrm T^2=1$ on markings makes the two signs of the exponent equivalent. Here $\mathrm T$ denotes the twist in (9.18), distinct from the antilinear operator $T$ in Section 1. On a block of length $2j$, both eigenspaces of $L_{\mathrm{St}_{2j}}$ have dimension $j$, so the restriction of $\det_i$ to each of the two orthogonal multiplicity factors is the $j$th power of the determinant. This flips the marking precisely for lengths $2\bmod 4$. If the target is $\widetilde C$, (9.16) on pages 63–64 additionally requires tensoring with $\det_i^{-1/2}$, so the effective exponent is $-(p'-q'+1)/2$. Thus the $\widetilde C$ term of (9.32) on page 67 should use

$$
 \mathrm T^{(p'-q'+1)/2}\qquad\text{in place of}\qquad
 \mathrm T^{(p'-q'-1)/2}.
$$

The two differ by one application of $\mathrm T$. The reverse direction (9.31) already has $+1$. This explains why the descent formula for signed diagrams can be retained even though the lift of marked diagrams still needs adjustment.

## 6. Which issues the rank-one check can distinguish

Take $s=(\widetilde C,1,1),\ s'=(B,1,0)$, $F=L=R_1,\ F'=L'=1,\ J=J'=\kappa$. For the row vector $\phi=(a,b)$,

$$
 \phi^*=(-b,a)^{\mathsf t},\quad L_W\phi=(-b,a),\quad
 \Omega_0(L_W\phi,J_W\phi)=-(|a|^2+|b|^2).
$$

This already disproves the original assertion that the bare trace satisfies positive definiteness in the smallest possible dimension. Using the corrected $-i$ eigenspace and taking $\phi=(1,i)$ gives

$$
 e=\phi^*\phi=\begin{pmatrix}-i&1\\1&i\end{pmatrix}
     =-i\mathring X,\qquad e'=\phi\phi^*=0.
$$

$\ker e=V_i$ is the $+i$ eigenline of $L$, so $\mathscr O(2)=(1,0)$. Choosing $\phi=(1,-i)$ instead gives $\ker e=V_{-i}$ and hence $(0,1)$. The group $K_{\mathbb C}$, which commutes with $L$, cannot interchange these two lines. Both nilpotent matrices lie in $\mathfrak p$, and only the former agrees with (9.13) and the source signature $(1,0)$.

On the correct orbit, $\mathcal X$ has weight $+1$ under $\mathrm{GL}(V_i)$, and the vacuum has weight $-1/2$. Taking the trivial character of the source, (9.16) subtracts another $1/2$, and the resulting weight $-1$ is nontrivial on the $\mathrm O(1)$ of the multiplicity space for length two. Thus **the orbit is $(1,0)$, and the marking is $(-1,0)$**. This is distinct from switching to $(0,1)$.

## 7. Correspondence with Lean proofs

[The blueprint for real forms and polarization](../lean/blueprint/src/chapters/forms.tex) links each item to
the proofs under [Classical](../lean/CombUnipotent/Classical). The real
Cartan decomposition on a single space is given by real_decomposition, and positive definiteness on Hom is given by homB_pos.
creation_action_kernel assumes the unitary adjoint and Heisenberg commutator identities.
marked_lift_BM assumes the differential identity for the vacuum character. These assumptions remain explicit in the theorem statements.

[RankOne.lean](../lean/CombUnipotent/Classical/RankOne.lean) computes the moment maps and the marking,
[Compute.lean](../lean/CombUnipotent/MYD/Compute.lean) obtains the same rank-one marking from the painting.
[Relabel.lean](../lean/CombUnipotent/MYD/Relabel.lean) proves that the two cycles obtained from compatible descent chains before and after the revision
correspond under a termwise involution. For detailed numbering, combinatorial corrections, and the scope of the main theorems, see
[Corrections to the two papers](../papers/BMSZ_combinatorial_corrections.md).
