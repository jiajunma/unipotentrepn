# The metaplectic Levi in the chamber test

[The group law J140–142](mp-phase.md) ·
[The normalized pair N1–3](sections.md) ·
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[#794](https://github.com/jiajunma/unipotentrepn/issues/794)

We need the sign on the diagonal subgroup in [I28](../lifts/paired-tests.md).
The compression works on upper matrices as well. On the Levi it matches
the product and the negative component of the real linear group.
[J145–147](mp-projection.md) continue the calculation on upper
matrices, including the projection in stages and the compact factor.

## J143. The compression determines the determinant

Let the real isotropic space have dimension $k$ and
choose an orthonormal real frame on it. Its $L$-multiple
is perpendicular for $B(L-,-)$ by isotropy. Take the
complex span of the frame, of dimension $k$ with complex
structure $L$, followed by the orthogonal residual space.
In these coordinates $E$ denotes the rectangular injection
into the first $k$ coordinates. Its entries are real.
In particular $E q$ for **real** $q$ describes precisely
the isotropic space.

Let $p$ preserve this space, $a$ its real action there,
$g$ its residual symplectic action, so the diagonal blocks
in the real three-space order are $a,g,a^{-\mathsf t}$.
Indeed the symplectic perpendicular is the sum of the
isotropic and residual blocks, and preservation of the
pairing identifies the last action. The matrix $C_p$ of
J141 has lower right block $C_g$. To see this, evaluate
on a residual vector and on its $L$-multiple and project
to the residual space. The projected real map is $g$.
Define
$$
                    D_p=1+E^\dagger Z_p E .
$$
It has positive Hermitian part by (J175). Evaluating
on the real frame gives $C_p E+B_p E=E a$. This is
an equality of complex matrices by testing all real
coordinate columns. Therefore
$$
        (E^\dagger C_p^{-1}E)a=D_p,\qquad
                 \det C_p=\frac{\det a\,\det C_g}{\det D_p}.
                                                               \tag{J178}
$$
For the determinant, eliminate the lower left block of
$C_p$ by multiplying on the right by a lower unit
triangular matrix with lower entry minus $C_g^{-1}$
times that block. The upper left block of the result
is the Schur complement. Its inverse is the upper
left block of $C_p^{-1}$, by inverting this product.
This proves (J178) also with an empty residual block.

## J144. The diagonal group with one sheet coordinate

Use $\ell(a,g)$ for the diagonal matrix in these real
blocks. The two complex parts of its first complex
block are
$$
                 (a+a^{-\mathsf t})/2,\qquad
                 (a-a^{-\mathsf t})/2.
$$
In fact the real and imaginary parts of $q+\mathrm i t$
go to $a q$ and $a^{-\mathsf t}t$, respectively.
Thus $D_{\ell(a,g)}$ is real and $r(D_{\ell(a,g)})=1$
by J140. The Levi in (J177) is exactly
$$
 \begin{split}
   &(a,g,z),\qquad z^2=\operatorname{sgn}(\det a)\phi(C_g),\\
   &(a,g,z)(b,f,w)=(ab,gf,zw\,r(1+Z_g W_f)).                \tag{J179}
 \end{split}
$$
The first line follows from (J178). In the correction
for the second line, the first block is real with
positive Hermitian part and contributes one. This uses
all invertible real $a,b$, including opposite signs of
their determinants.

In particular the real linear preimage has the exact
description
$$
           (a,\lambda),\qquad
           \lambda^2=\operatorname{sgn}(\det a),
$$
with ordinary product in both coordinates. Its elements
over negative determinant have $\lambda=\pm\mathrm i$.
For a reflection of order two the lifts square to the
nonidentity deck element. The linear preimage and the
residual preimage commute. The product map
$((a,\lambda),(g,\xi))\mapsto(a,g,\lambda\xi)$ is onto
by choosing either $\lambda$ and setting $\xi=z/\lambda$.
Its kernel is the simultaneous sign, so the two
individual deck elements represent the same nonidentity
central element. If the residual dimension vanishes,
both residual roots over the identity are still used.
These statements include $k=0$ with the same convention.
