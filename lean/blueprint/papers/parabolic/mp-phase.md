# A determinant formula for multiplication on the specified cover

[JAMS (4.6)–(4.7) and A-9.5](https://doi.org/10.1090/jams/1082) ·
[The compact character in v7, p. 19](https://arxiv.org/pdf/1712.05552v7#page=19) ·
[Compact model C1, C8](../ac/compact.md) ·
[The resulting linear and residual lifts](mp-levi.md) ·
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)

Use the real symplectic row $M$. We identify the sheet
coordinate on all matrices. This will give the Levi projection
of a lifted upper matrix by a single compression. In particular
the projection will require no choice of either Levi lift.

The circle function below is the phase of the determinant of
the complex linear part, as in
[Rawnsley, Lemma 11 and §4, p. 2047](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rawnsley.pdf#page=4).
There the real lift of a cocycle is relevant for a universal
cover. We need only a square root. We compute it by positive
matrices. The complex structure here is $L$ on the $J$-real
space of C1, so the complex vector $x$ identifies with
$x-\mathrm i Lx$ in the $+\mathrm i$ space. This fixes the
choice of (4.7). In particular $J$ in the paper's model of
the real form must be distinguished from the compatible
complex structure in the description of a circle function.

## J140. A continuous square root on matrices with positive real part

Use $\phi(A)=\det A/|\det A|$ for a nonsingular square
complex matrix. Assume $A+A^\dagger>0$, which implies
invertibility by the quadratic form test. Put
$$
 U_A=A(A^\dagger A)^{-1/2},\qquad
                 r(A)=\phi(1+U_A).
                                                               \tag{J174}
$$
Indeed $U_A$ is unitary and has no vector with eigenvalue
$-1$. If $U_A v=-v$, then $U_A^\dagger v=-v$, so on a
nonzero such $v$ the real part of $\langle v,Av\rangle$
would be $-\langle v,(A^\dagger A)^{1/2}v\rangle<0$.
The two identities
$$
 \overline{\det(1+U_A)}
     =\det(U_A)^{-1}\det(1+U_A),\qquad \det U_A=\phi(A)
$$
give $r(A)^2=\phi(A)$. The function is smooth by positive
square roots. For instance scale $A^\dagger A$ by a fixed
positive scalar near any point so the difference from the
identity has norm less than a fixed number below one. The
binomial series for the inverse square root and its termwise
derivatives converge there, and the scalar identity on
eigenvalues gives the formula. The spectral decomposition
of positive Hermitian matrices here follows by maximizing
the quadratic form and restricting to perpendicular spaces.

This root equals one on real matrices in its domain. The
straight line from $1$ stays in the real domain, the real
determinant stays positive, and the root starts at one.
It multiplies on block sums and respects unitary conjugation
by the same properties of positive roots and determinants.
The empty matrix has phase and root one.

## J141. Two contractions

In orthonormal complex coordinates on the real symplectic
space write a real matrix as $g z=C_g z+B_g\bar z$. Thus
on the complexification its two-by-two matrix is
$$
             G=\begin{pmatrix} C_g & B_g\\
                       \overline{B_g}&\overline{C_g}\end{pmatrix}.
$$
The symplectic condition gives
$G^\dagger\operatorname{diag}(1,-1)G=\operatorname{diag}(1,-1)$.
Indeed on vectors $(z,\bar z),(w,\bar w)$ the form is the
difference of a Hermitian pairing and its conjugate, a fixed
nonzero scalar times the real symplectic form. This follows
from the metric $B(L-,-)$ and the choice of $L$. These real
vectors span the complexification since we can also insert
$\mathrm i z$ in the first position with its conjugate in
the second. Inverting gives the identity with $G,G^\dagger$
interchanged. In particular
$$
           C_g^\dagger C_g-B_g^{\mathsf t}\overline{B_g}=1,
                 \qquad C_g C_g^\dagger-B_g B_g^\dagger=1 .
$$
Thus $C_g$ is invertible. For
$Z_g=C_g^{-1}B_g$ and $W_g=\overline{B_g}C_g^{-1}$,
$$
  1-Z_g Z_g^\dagger=C_g^{-1}(C_g^{-1})^\dagger,\qquad
  1-W_g^\dagger W_g=(C_g^{-1})^\dagger C_g^{-1}.             \tag{J175}
$$
Both are positive definite, so $Z_g,W_g$ are strict
contractions by the unit sphere bound and equality of
the two adjoint norms. The zero space is immediate.
The linear part of the product now has the factorization
$$
              C_{g h}=C_g(1+Z_g W_h)C_h .                    \tag{J176}
$$
The middle matrix has strictly positive Hermitian part
by Cauchy–Schwarz. All conjugations in (J175)–(J176)
are ordinary complex matrix conjugations in this frame.

## J142. Matching the given group, including rank zero

On the given double cover one can use coordinates
$(g,\zeta)$ with
$$
 \zeta^2=\phi(C_g),\qquad
 (g,\zeta)(h,\xi)=\big(gh,\zeta\xi\,r(1+Z_g W_h)\big).        \tag{J177}
$$
Here is the comparison, starting only with the compact
description of the given cover. Write $g=k p$ by real
polar decomposition, $p$ positive symmetric. The factors
are symplectic by C8. Indeed the adjoint of a symplectic
matrix is obtained by conjugating its inverse by $L$.
Positive powers of the resulting positive symplectic
matrix preserve the form by pairing its reciprocal
eigenspaces. The compact $k$ is unitary. The linear part
of $p$ is positive Hermitian, since as a real map it is
the mean of $p$ and $L p L^{-1}$. Hence
$\phi(C_g)=\det_{\mathbb C} k$.

There is a canonical lift $\widehat p$ of every such $p$,
the square of **either** lift of $p^{1/2}$. The two squares
coincide by centrality and order two of the kernel. This
choice is smooth by local sheets, and $\widehat 1=1$.
For $\widetilde g$ over $g$ take the value of the compact
half determinant on $\widetilde g\widehat p^{-1}$ as
$\zeta$. By C1 it gives exactly the two roots. Given
$(g,\zeta)$ recover that compact lift and multiply on the
right by $\widehat p$. These are mutually inverse smooth
maps in the indicated coordinates.

For a pair of inputs the claimed product and the actual
one have the same squared coordinate by (J174) and (J176).
Their ratio is a continuous sign. Keep the two compact
lifts and contract each positive factor to one through
its positive powers with the indicated lifts. At the
compact endpoints $B_k=0$ and the compact half determinant
is a character, so the sign is one. This proves (J177)
on the actual group. Associativity thus holds on the
whole formula, with no choice of arguments of complex
determinants. In rank zero the formulas give the two
points $(1,\pm1)$ with their given multiplication.
Taking the opposite compact half determinant conjugates
both sheet coordinates and the correction factor.
