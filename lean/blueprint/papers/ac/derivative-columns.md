# Estimating derivative columns after a cut

[AC companion](README.md) · [#613](https://github.com/jiajunma/unipotentrepn/issues/613) · [#611](https://github.com/jiajunma/unipotentrepn/issues/611) · [The symmetric calculation](symmetric-derivative.md) · [Two separate rank tests](mixed-rank.md#mr1-statement)

We need bounds in both directions on a cut of an ordered row space. A single arrow will have a **partial flag** on its target. The two rank bounds involve possibly different points. The proof uses commuting position tests, then a quotient by explicitly written normal derivatives.

## RC1. Arrow hypotheses

Let $X:R\to T$ with $\dim R=r$. Write $Y:T\to R$ for the opposite derivatives. Split $T$ into an ordered list of blocks and let $Q$ consist of block upper triangular matrices, with full general linear diagonal groups apart from at most one full orthogonal group on a nonsingular symmetric block. All strict upper blocks are allowed. Take an equivariantly simple module over the Weyl algebra for $X$ with the ordinary strong action of $Q\times\mathrm{GL}(R)$ for $X\mapsto g X h^{-1}$. Equivariance means pullback vector fields for the differential. The argument works after a fixed character twist making this condition hold. Suppose $X$ attains rank $r$ on its position support and $Y$ attains rank $r$ on the exchanged support.

The group has finitely many position orbits. Indeed changes of basis on the domain retain only the image. On the image choose a basis adapted to intersection with the initial segments of $T$. At each step the images of the new basis vectors in the current block are independent. A shear into the earlier blocks can clear their earlier coordinates, retaining the previous basis vectors. Thus an orbit is determined by the dimensions $b_j$ of those images and, for an orthogonal block, their Gram rank. The argument applies with the order reversed and the matrix groups dualized. We use the following consequences.

* The rank attaining each maximum, the full injection or surjection test and all further invariant open tests in one polarization hold at the dense orbit. For a proof use ordinary simple summands as in [OQ2](coupled.md#oq2-simple-equivariant-recovery). A finite set of ordinary generators is obtained from the orbit span of one nonzero vector. Lie stability on finite spans gives stability for the identity component, by triangular operations and the reflection or Cayley argument on the special orthogonal group. The quotient by that component is finite. Thus the module is a finite sum of ordinary simples with isotypic parts permuted transitively. By [DL1](differential.md#dl1-extension-from-an-open) their irreducible supports have dense connected orbits, and these form one full orbit. For a different collection of commuting positions the same argument applies to the symmetries which still act on those positions. In particular the two global rank tests, invariant under the entire group and under its exchange, hold on **every** ordinary summand.
* All the orbit charts just used admit the normal-kernel and transport calculation of [DL2–DL3](differential.md#dl2-normal-derivatives). In more detail, start with the last row block, pivot on a maximal independent set of columns there and subtract their linear combinations in the other columns. The residual lower corner is the difference from those combinations, in the unused rows. Set those differences to zero as coordinates. The remaining earlier rows on the pivot columns are free, and the earlier rows in the other columns after subtraction give a smaller ordinary matrix problem. In an orthogonal block the pivot frame has additional symmetric coordinates as in [RG4](symmetric-derivative.md#rg4-pullback-to-a-rectangular-frame), with its fixed-rank Schur corner set to zero. Repeating gives independent normal coordinates. Completing the frames and reversing the operations give transporters with the square roots in RG2 and RG4. Differentiating after adjoining roots is legitimate by $2u\,du=d(u^2)$ for a unit $u$. These local sections also prove the tangent surjectivity. Equivalently use constant-rank minors and the Gram submersion at an injection.
* After dividing the stabilizer action on the normal-kernel fibre by the normal determinant, a simple has a line there. Indeed the diagonal factors preserving the image in each block have connected general linear factors and possibly two orthogonal factors as in RG4. The action on the kernel of $X$ adds a general linear factor. To see the remaining kernel is unipotent, use the split image and split the domain into it and its kernel. In the target, the allowed off-diagonal maps must preserve the image. In the source the action on the image quotient is forced, with a free block into the kernel. In the orthogonal block refine by the radical, the nondegenerate part and the dual radical as in RG4. The resulting kernel is unitriangular, with zero-differential characters trivial by exponentiating. Thus only a product of determinant signs survives and its simple representations are lines, by the commuting sign projections. Simplicity of the fibre follows by extending an invariant subspace by transport and normal derivatives on the orbit open, then using DL1. The two bits at an orthogonal block below are always read **after** normal division.

## RC2. A lower bound on an initial segment of the dual

For a cut write $T=P\oplus F$, with $P$ the initial segment. Put $A=\operatorname{pr}_F X$ and $D=Y|_P$. Denote their maximum ranks by $a,d$. We claim
$$
                          r-d+a\le\dim F .
 \tag{RC}
$$
The number $a$ is the sum of the position counts in $F$. Here is why the other term can be tested in the same smaller module.

Exchange only the $P$-rows, using positions $(D,A)$. On block diagonal groups subtract the determinant character of the exchanged space as in [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange). This gives ordinary strong actions and changes no ranks. The shear with block $F\to P$ has vector field linear in $A$ times derivatives in the $P$-rows. It acts locally nilpotently by its algebraic additive group action. In the mixed positions these fields are exactly the linear combinations of entries of $AD$ up to sign. Thus $AD=0$ on the mixed support. Both rank tests persist because they concern unchanged commuting operators. On an ordinary simple summand the mixed support is irreducible and the two tests are attained together.

Freeze $D$ at its dense orbit under the block group on $P$ and the group on $R$. This is the dual version of RC1. We can work with the partial exchange of an equivariant summand for the block diagonal groups. The connected components already acting on the original ordinary simple still act after the exchange on these blocks, and their finitely many translates yield the same three rank maxima for $D,A,Y$. The normal-kernel fibre with coefficients in the Weyl algebra of $A$ retains the position test on $A$ and the test
$$
              \operatorname{rank}\big(Y|_F\bmod\operatorname{im}D\big)
                              = r-d .
$$
For precision, the latter is the full rank of the block matrix $(D,Y|_F)$ in commuting variables. Keep $D$ and exchange all $A$ variables, or use the second rule in [UD1](adjacent-unitary.md#ud1-keeping-position-tests-under-transport) on the fibre. In a frame for $D$ the tests are ranks of the transported coefficient matrices. The normal kernel before and after exchange is the same vector space, since its defining coordinates are in $D$ alone. This proves preservation of both tests separately. The same reasoning retains $AD=0$ on the positions.

Write $R=R_D\oplus R_0$, $R_D=\operatorname{im}D$. The entries of $A|_{R_D}$ act locally nilpotently, so remove these variables by DL2, keeping their normal kernel. The remaining arrow is $A_0:R_0\to F$ of maximum rank $a$ and its dual has maximum rank $r-d$. Indeed the latter dual uses exactly the projection in the preceding display. Its entries commute with all the removed variables and derivatives. The subgroup $\mathrm{GL}(R_0)$ fixing $R_D$ acts ordinarily and strongly after division by the two normal determinants. Those are genuine matrix characters of the stabilizers. Take an ordinary simple summand, using the fibre simplicity of DL3 and the finite component argument of RC1, or the connected stabilizer on the original connected orbit. The two ranks are invariant under all the stabilizer changes on the quotient. Apply [MR1–MR4](mixed-rank.md) to $A_0$ with that general linear action. This proves (RC), allowing $R_0=0$.

## RC3. What remains after the last blocks are fixed

Now specify a single block $M$ and write $T=E\oplus M\oplus F$ in order. Let $a,d$ be as in RC2 with $P=E\oplus M$. On fixing the position $A$ instead of $D$ we will bound $d$ from above. Put $h=r-a$ and let $b$ be the image count of the $M$ block. If this block is orthogonal, write $t$ for the Gram rank there, $\alpha,\beta$ for the two bits on the nondegenerate image and its residual orthogonal complement as in RG4.

Apply DL3 to the orbit of the map $A:R\to F$, retaining all earlier variables as coefficients. Choose a complement to $\ker A$ in $R$. Changes by a shear from $F$ to $P$ act by translations of the $P$-rows on this complement and fill those entries. Their differentials are locally nilpotent and have zero normal correction since the $A$ positions are fixed. Thus on the fibre they give the polynomial module in the translated entries tensored with their joint derivative kernel, by coefficient extraction as in [UD4](adjacent-unitary.md#ud4-removing-the-translations). The remaining positions are
$$
             (V_*,U_*):\mathbf C^h\longrightarrow E\oplus M .
$$
They attain the ranks prescribed by the original split image. Their derivative rank is $d$. Indeed the initial segment derivative test persists by UD1 because its entries commute with the $A$ positions and the orbit change preserves the tested rank. A minor meeting a removed column has a derivative of the polynomial factor in every term. Such minors act locally nilpotently and do not increase the maximum rank. Here and below a derivative matrix is sometimes transposed to use the same row and column labels as the positions.

On this remaining module the group on $E$, the diagonal group on $M$, the shears $M\to E$ and $\mathrm{GL}_h$ act with the ordinary pullback differentials. Use the normal determinant division in DL3. On the polynomial translation factor the diagonal changes act by vector fields, zero on its constants. The removed characters produce no freedom of choice. In particular the two bits in the orthogonal case can be read in the original orbit as follows. Split the image using a basis at the original point. The group on the nondegenerate part of the $M$ image acts there with the matching domain action and fixes the $F$ rows and their lifting columns. The other orthogonal group acts on the unused complement. These are the very same stabilizer elements on the remaining orbit. In successive normal kernels the determinants multiply, by the exact sequence of normal spaces of the base and the fibre on a transporter chart. The free translation directions add no normal space. Thus the bits after division agree.

Here is the simplicity check for this removal. The base action needed for DL3 uses only the diagonal groups at the cut, $Q_P\times Q_F\times\mathrm{GL}(R)$. Omitting the shears from $F$ to $P$ preserves equivariant simplicity because all ordinary submodules are stable under these connected groups by their Lie operators. The stabilizer at $A$ acts on the polynomial factor and the remaining derivative kernel. Its copy of $\mathrm{GL}(\ker A)$ and $Q_P$ acts on the kernel as claimed. A column shear from the chosen complement into $\ker A$ has field differentiating only the removed columns, hence acts trivially on the kernel after normal division. The remaining block action on the complement, paired with $Q_F$ preserving $\operatorname{im} A$, commutes with the indicated action on the kernel. Its infinitesimal action on the kernel is zero, since it changes only the removed columns. By the stabilizer calculation in RC1 it acts there through commuting signs. Only one simultaneous sign can occur, since each eigenspace tensored with the polynomial factor is stable under the stabilizer and the coefficient algebra. DL3 now gives equivariant simplicity of the remaining module. If $A$ has rank zero, take the whole domain as its kernel.

The same reasoning applies in RC2 with the dual order and opposite side of the cut, using the free normal derivatives of the zero columns instead of a polynomial factor. In that case a shear changing a lift from the quotient by $R_D$ differentiates the surviving columns with coefficients in the zero columns, hence vanishes on the normal kernel. Partial exchange does not disturb stability of submodules under omitted shears. Their actions on the vector space still integrate the transported Weyl operators. In using DL3 with a coefficient Weyl algebra one can take its level $j$ to be Bernstein degree at most $2j$, so the action quadratics have level one, commutators lower level, and its graded ring is generated by the first level. The normal-kernel proof itself needs only the operator formulas.

## RC4. Resolving the dependent columns

Put $c=h-b$ and choose the first $b$ columns so that $U_*$ there is a full frame $U$ in $M$. Denote the same columns of $V_*$ by $V$. Write $X_1$ for their stack $(V,U)$ and $X_2$ for the remaining $c$ columns. Locally on the position orbit they have the form
$$
                X_2=\binom{W+VZ}{UZ}
$$
for $Z$ of size $b$ by $c$ and $W$ of size $\dim E$ by $c$. This holds by the rank $b$ of $U_*$. The $E$-rows of $X_1$ are free since $M\to E$ shears fill them. The variable $Z$ is free by column shears. The remaining orbit conditions are the chosen injection type on $U$ and an orbit condition on $W$ for the group on $E$ and $\mathrm{GL}_c$.

The normal-kernel line divided by its normal determinant is the exterior product of the line for $U$ with a line for $W$, pulled back in $V,Z$. Indeed at $V=Z=0$ the frame changes of the two parts act independently and the characters restrict to their product. Column addition produces $Z$ and a row shear produces $V$ without changing $W$, using a left inverse of $U$ on the pivot. These are connected unipotent transports. More explicitly, on this orbit choose the two separate transporters for $U,W$ at $V=Z=0$, then use the two shears. After normal division the stabilizer differential is zero. Differentiating the transporter along any coordinate gives the pullback field with no scalar on the transported frame, since any ambiguity is an infinitesimal stabilizer. Restoring the normal determinant gives precisely (DL2). Thus in independent normal coordinates the free variables have ordinary polynomial sections, and the two lines keep their own derivative actions. This argument works after choosing local roots and then descending, as in DL3. At the orthogonal block this is exactly the sign line of [RG4](symmetric-derivative.md#rg4-pullback-to-a-rectangular-frame).

We give an explicit change of variables for computing the **original** derivatives, including the dependent columns. Adjoin an independent matrix $Z$ and put
$$
                   X_2=X_1 Z+\binom{W}{N}
$$
where $N$ initially has **all** $\dim M$ rows. Use a module in the variables $(U,V,Z,W,N)$ given by the product of the chosen module on $U$, polynomials in $V,Z$, the chosen module on $W$, and the free normal derivatives on $\delta(N)$. Invert the chosen frame and orbit pivots. Make the displayed change to $(X_1,X_2,Z)$ and quotient the vector space by the sum of the images of the derivatives in $Z$ at fixed $X_1,X_2$. These commute with all the original Weyl letters, so the quotient is a module for them.

Here is a check that this gives the required original local calculation. Pick the invertible $b$-rowed submatrix $U_0$ of $U$, write $U_1$ for its other rows, and write $L_0,L_1$ for the two matching row parts of the lower block of $X_2$. Set
$$
 Z_0=U_0^{-1}L_0,\qquad
 F_0=L_1-U_1Z_0,\qquad W_0=(X_2)_E-VZ_0,\qquad z=Z-Z_0 .
$$
Then
$$
        N_0=-U_0z,\qquad N_1=F_0-U_1z,\qquad W=W_0-Vz .
$$
The reduced support has $z=0,F_0=0$, with the specified base conditions on $U,W_0$. Denominators in $W$ and $W_0$ correspond there, and inverting either is sufficient by the finite Taylor expansion since $z$ acts locally nilpotently. By DL2 the module is free in the normal derivatives of $z$. The derivatives in $Z$ at fixed $X_1,X_2$ are exactly these derivatives. The quotient keeps just their order zero, namely the normal kernel for $z$. This identifies it with the original module on the chart.

For clarity, in this identification the vector represented with $\delta(N)$ becomes, up to a nonzero constant,
$$
                    (\det U_0)^{-c}\delta(F_0)
$$
times the original two sections in $U,W_0$, evaluated with $Z=Z_0$. Indeed the change of normals from $(z,F_0)$ to $N$ has determinant $\det(-U_0)^c$, so its delta generator has the inverse factor. In local equations for the other normal variables the change is block triangular with this same determinant. Terms from replacing $W_0$ by $W_0-Vz$ vanish on the full normal kernel, except for the off-diagonal normal change which has determinant one. Alternatively (DL2) gives exactly the logarithmic derivative of the inverse determinant when differentiating at fixed $z,F_0$. This verifies the derivative identification on the generating normal kernel, hence on its normal derivatives. In particular a nonzero product of normal-kernel sections independent of $V,Z$ gives a nonzero class. The pivot factor is a unit on the chart and is included in that class.

## RC5. The two inequalities

Write $D_1,D_2$ for the two derivative matrices in the original variables $X_1,X_2$, using the same array shapes as those positions. Before the derivative quotient in RC4 they are
$$
              D_2=\partial_{(W,N)},\qquad
              D_1=\partial_{(V,U)}-D_2 Z^t .
$$
These entries and the coefficients $Z$ commute. Take the product vector of RC4, constant in $V,Z$ with a nonzero section on $W$ and the indicated vector on $U$. On it the matrix $\partial_{(V,U)}$ has derivative rank bound $l=0$ in the general linear case. In the orthogonal case take $l=b-t$ or $b-t+1$ from RG4, using $b$ if $t=0$. Thus each minor of $(D_1,D_2)$ of size $c+l+1$ kills this vector. In the expansion after the column shear, at most $c$ columns can come from $D_2$, and the remaining minor of $\partial_{(V,U)}$ kills the vector. This computation takes place **before** the quotient, so multiplication by $Z$ on that quotient is unnecessary. It gives the same annihilation of the nonzero class by the original derivative minors.

Clear the original chart denominators on one vector, as in RG1. More explicitly take a principal open through an orbit point supporting this normal-kernel line, using the frame and Gram pivots and a chart on $W_0$. On restricting a simple equivariant module, select an ordinary simple summand on which the vector has nonzero projection. Localization on that summand is injective. A power of the common denominator gives a global vector there and RG1 gives the rank bound. All ordinary summands in the original equivariant calculation have the same rank maxima by the group translations, which preserve the ranks. Equivalently one can apply the same argument on each surviving chart of the transitive fibre. This proves
$$
 d\le
 \begin{cases}
         h-b                    & M\text{ general linear},\\
         h-t+1                  & M\text{ orthogonal},\\
         h-t                    & M\text{ orthogonal with }t=0
          \text{ or }\alpha+\beta\equiv b-t\pmod2 .
 \end{cases}
$$
The last improvement applies also when $t>0$ and the residual orthogonal factor is absent by the choice in RG4.

Put $a'=\dim F-a$. Compare with $r-d\le a'$ from (RC), recalling $h=r-a$. We have proved
$$
 \begin{array}{ll}
    a+b\le a' & \text{at a general linear block},\\
    a+t\le a'+1 & \text{at an orthogonal block}.
 \end{array}
 \tag{RC5}
$$
In the second line, equality requires both orthogonal factors to have positive dimension and
$$
                    \alpha+\beta\not\equiv b-t\pmod2 .
$$
These are estimates on the dense position counts **given** the open reverse rank test. They require no identification of the dense orbit under Fourier transform. If $b=0$ the column change uses no pivot and the first estimate becomes $a\le a'$. If $c=0$ the derivative quotient is the identity. In particular the symmetric test with no extra columns applies to a single Grassmannian of middle subspaces.

For [#613](https://github.com/jiajunma/unipotentrepn/issues/613) take `BMSZ.AC.RealLinear.cut_rank` and `derivative_columns` for these steps. The application to a chain also needs the action of the actual coarser flag stabilizer and the transfer of its two determinant bits.
