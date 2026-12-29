# The rectangular graph behind two polarizations

[AC companion](README.md) · [#494](https://github.com/jiajunma/unipotentrepn/issues/494) · [#495](https://github.com/jiajunma/unipotentrepn/issues/495) · [#496](https://github.com/jiajunma/unipotentrepn/issues/496) · [JAMS 3.6 and 5.2](https://doi.org/10.1090/jams/1082)

Return to [SC1–SC3](symplectic-source.md) for a $C$ or $M$ target. In a balanced deletion one may first see the dense nondegenerate image on only one side. We compare the two possible descents without presupposing which top terms survive. The coordinates used below are also useful for reading a rank obstruction from the **preceding** oscillator.

## GP1. Statement and actions retained on the open

Let $R$ be the chosen space of columns of dimension $r$ and $V=P\oplus Q$ an orthogonal decomposition with dimensions $k,l$ and $k+l=n$. In this polarization suppose the maximal position rank of $X:R\to V$ is $k$ and a nondegenerate image of this rank occurs on the coordinate support of $N$. At that orbit let $T$ be the smaller orthogonal pair module of (SC2), with $P$ identified with the image. The two signs are attached to $P,Q$ as in SC3. Let $H=\mathrm O(P)\times\mathrm O(Q)$.

We prove two statements.

1. There is a simple $H$-equivariant module on matrices $Z:P\to Q$, with coefficient algebra $B'$, that describes $N$ over the full projection to $P$. On the chart of nondegenerate graphs its fibre is $T$. Its differential rule is (GP4) below.
2. If the maximal **opposite** position rank is $l$, there is a nondegenerate dense position orbit also on that side. Applying SC2 on the other side gives the **same** $T$ with its original ordered signs. This equality concerns the actual actions of both orthogonal groups.

Throughout, simplicity with respect to $H$ includes the entire differential algebra and $B'$. It holds for $N$ because any submodule is stable under the connected parts of both groups by the Lie condition in OQ2. In positive dimension $H$ meets both components of the full orthogonal group, by taking a reflection in a nonzero block. The compact general linear cover is connected in positive rank, with the prescribed deck scalar in all ranks. Thus the joint simplicity in OQ2 applies. Use the original algebraic group actions on the **same vector space** through all exchanges of Weyl letters. In particular a Fourier calculation with $H$ will preserve its action on the vectors, without a choice of new determinant extension based just on the Lie algebra.

## GP2. Removing a projected frame

Write $X=(A,C)^t$ in block-column notation, with $A:R\to P$ and $C:R\to Q$. On the open where $A$ is onto, the support has $C=ZA$. Indeed $\operatorname{rank}X\le k$ everywhere and $A$ has rank $k$. The open meets the support since the nondegenerate image can be moved to $P$. Make the following partial Fourier change, with dual position $B:Q\to R$.
$$
             \partial_{C_{ij}}\mapsto B_{ji},
               \qquad C_{ij}\mapsto-\partial_{B_{ji}}.
 \tag{GP1}
$$
Put $D=AB\in\operatorname{Hom}(Q,P)$. Before the change take the pivot $A=(A_1,A_2)$ with $A_1$ square invertible, and use the coordinates
$$
                   Z=C_1 A_1^{-1},\qquad F=C_2-ZA_2.
$$
After the change write $B=(B_1,B_2)^t$ in the matching row blocks. The new coordinates are $A,D,B_2$, with $B_1=A_1^{-1}(D-A_2 B_2)$. By the chain rule each entry of $F$ becomes the negative derivative in the corresponding transposed entry of $B_2$ **at fixed $A,D$**. Also $Z$ becomes the negative transposed derivative in $D$ and $\partial_Z$ becomes multiplication by the transpose of $D$. This last identity follows by differentiating $C=ZA+(0,F)$ with $A,F$ fixed. All formulas are in trace pairing.

Thus the normal kernel $F=0$ in the sense of [DL2](differential.md#dl2-normal-derivatives) becomes the space of sections constant along the translations $B\mapsto B+K$ with $AK=0$. By (DL1) the entire mixed module is polynomial in the free fibre variables over this kernel. In fact $\partial_{F}$ before exchange is multiplication by the transpose of $B_2$ afterwards. The kernel and its $D$-derivatives are independent of the pivot. Changing a lift of a base derivative by a vertical vector field kills the kernel. In particular it carries the differential module in $A,D$, with all derivatives at fixed $D$ computed **after** (GP1). This convention avoids a change of normal volume between pivot charts.

The column group $\mathrm{GL}(R)$ acts on the mixed positions by $(A,B)\mapsto(Ag^{-1},gB)$ and fixes $D$. Its Lie action is the vector field plus
$$
                   (k-n/2)\operatorname{tr}
                      =\tfrac{k-l}{2}\operatorname{tr}.
 \tag{GP2}
$$
Indeed the original scalar was $n/2$ times trace, and commuting the $l$ exchanged rows past their derivatives subtracts $l$ times trace. Divide by $\det_R^{k-n/2}$ in the original action, on the same root as in SC2. This is precisely the twist in (SC2), and removes the deck scalar. The frame $A$ is now a transitive variable with connected stabilizer, a general linear group on the kernel times free lower blocks. Choose sections by pivot completion. The relative argument of DL3 removes this frame on the translation kernel, since the column action is given by its vector fields, with no action on $D$ or $B'$. Equivalently the invariant sections of the kernel are the constant sections in $A$ and generate it freely over the frame functions. This argument works over the entire $D$-space, with no rank hypothesis on $D$.

We obtain a module $\mathcal R$ on $D$ such that on $A$ onto the mixed module, with the column action corrected, is
$$
                      (A,B)\longmapsto AB
                     \quad\text{pullback of }\mathcal R .
 \tag{GP3}
$$
The action of $H$ on $D$ and $B'$ is the one induced from the two blocks. It acts on the constant sections since it preserves translations and commutes with the column group. The module $\mathcal R$ is nonzero and simple for the differential algebra with $B'$ and $H$. A proper nonzero submodule would pull back to one on the invariant open, contradicting DL1. This also follows from the product charts with coordinates $A,D,B_2$, which detect nonzero modules and quotients. Sections on the affine $D$-space are understood as in DL1. Write $\mathcal J$ for the inverse Fourier transform of $\mathcal R$ with $Z\mapsto-\partial_D^t$ and $\partial_Z\mapsto D^t$. It is again simple with $H$ retained.

In the original polarization the normal kernel on $A$ onto now has $A$-constant sections identified with $\mathcal J$, using the corrected column action. This description commutes with the operators $Z,\partial_Z$ just calculated and with $H$. In particular at $(A,Z)=((1,0),0)$ the action of $H$ on this graph fibre is the one in (SC2). To bring a moved $A$ back to that point, compensate the row action on $P$ by the column matrix with that block and identity on the kernel. The corrected column action is trivial on constant sections and corresponds on the original fibre to multiplication by $\det_R^{\,n/2-k}$. The ambiguity of this compensation is exactly the kernel removed in SC2.

## GP3. The graph connection

Over
$$
             \Delta=\det(1+Z^t Z)\ne0
$$
the graph is nondegenerate. The full orthogonal group acts by transport of such graphs wherever the projection to $P$ stays invertible. On their bundle with fibre $T$ write the rows of a Lie letter as
$$
                  Y=\begin{pmatrix}a&b\\-b^t&d\end{pmatrix}.
$$
The action on the $A$-constant sections in $\mathcal J$ is infinitesimally
$$
       v_Y^Z+\phi(Y)+(n-r)\operatorname{tr}(bZ),
       \qquad v_Y^Z Z=b^t-dZ+Z(a+bZ).
 \tag{GP4}
$$
Here $v_Y^Z$ acts by the graph differential operators and $\phi(Y)$ by the Lie generator in $B'$. We verify the scalar, which affects the rank test even though it vanishes on the block diagonal.

The original action of $Y$ is the pullback field plus $\phi(Y)$. Its positional part sends $A$ to $-(a+bZ)A-b(0,F)$ and sends $Z$ to the displayed vector field by the pivot formula. On $F$ its coefficient is $-(d-Zb)F$, by differentiating $C_2-ZA_2$. Choose a column letter $\gamma$ with
$$
       A\gamma=-(a+bZ)A,\qquad
       \gamma=\binom{-A_1^{-1}(a+bZ)A}{0}.
$$
Use it as a combination of constant column letters with coefficients on the left. Its pullback field has $A$ component $A\gamma$, fixes $Z$ and has zero $F$ component, since the bottom rows of $\gamma$ vanish. On $A$-constant sections the **field alone** acts by $(k-n)\operatorname{tr}\gamma=l\operatorname{tr}(bZ)$, subtracting the original $n/2$ trace from (GP2). The difference of the two fields has $A$ coefficient zero at $F=0$ and normal correction $(r-k)\operatorname{tr}(d-Zb)$ by (DL2). The sum is $(l-r+k)\operatorname{tr}(bZ)$ as claimed.

In this calculation the graph bundle really is the transported bundle with fibre $T$. An orthogonal matrix $\begin{pmatrix}a'&b'\\ c'&d'\end{pmatrix}$ carries a frame $A$ over $Z$ to the frame $(a'+b'Z)A$ over the new graph. It commutes with the corrected column action. Thus it transports $A$-constant sections, and its action over the zero graph is the stabilizer action in GP2. The local orthogonal transporters exist by GW2, or by choosing orthonormal frames of the graph and its perpendicular. Denote such a transporter from zero by $g(Z)$ with first projection $C(Z)$ on $P$. In transported coordinates a graph derivative $\partial$ acts by
$$
          \nabla_\partial=\partial+\phi(g^{-1}\partial g)
                   +(n-r)\frac{\partial\det C}{\det C}.
 \tag{GP5}
$$
Indeed in (GP4) take $Y=(\partial g)g^{-1}$, so inverse graph motion gives $-\partial$, and transport of the first frame gives $\partial C=(a+bZ)C$. Differentiating a section transported by $g$ cancels its transport term, exactly as in (GC11). The coefficient algebra is conjugated by $g^{-1}$. The whole action is therefore determined by $T$ with its algebraic stabilizer action. The formulas can be checked over the square-root extensions in DL3 and then descend.

## GP4. Two full projections

Assume also that the opposite maximum is $l$. The mixed module has nonzero restriction to $A$ onto and $B$ injective simultaneously, by [MR2](mixed-rank.md#mr2-commuting-tests). Here one need not change to a nonorthogonal splitting. Each ordinary simple summand has both rank maxima. By connected column and connected special orthogonal actions, its position support in the first polarization contains the nondegenerate rank-$k$ orbit under the connected groups. For the opposite rank test choose a generic orthogonal change of the complementary subspace $Q$ to make restriction of the opposite matrix injective. The open condition for a generic subspace in MR2 intersects nondegeneracy, as follows by multiplying the two nonzero minors on a basis matrix. The special orthogonal group acts transitively on the resulting nondegenerate subspaces of the given dimension. Any determinant mismatch is removed by a reflection preserving the subspace if $n>0$. Thus a witnessing opposite minor exists for our fixed test as well. Irreducibility of the mixed coordinate support on that ordinary summand now proves the assertion. This reasoning also applies when either block is empty.

On the larger open where just $B$ is injective, take the pullback of the same $\mathcal R$ by $D=AB$. This is a smooth product calculation using a pivot of $B$ to solve for the corresponding columns of $A$. It is simple with respect to $H$. In each chart its differential submodules are precisely pullbacks of submodules of $\mathcal R$, by coefficient extraction on the polynomial free variables and on the localized $B$-frame in DL1. The correspondence agrees across charts since the remaining frame pivots have nonempty pairwise intersections and the pullback detects nonzero subquotients there. Equivariance of a submodule is then exactly $H$-stability of its base submodule. On the joint open the module agrees with (GP3). By the graph argument of DL1 on the $B$-frame charts, it is the actual mixed module on $B$ injective. The identification respects the corrected column action as well. Indeed that action agrees on the joint open, and the two extensions have no submodule stable under $H$ that vanishes on the joint open. For the graph argument on this nonaffine open one can contract separately in each principal piece, using the simultaneous membership condition of DL1 on the overlaps. This makes the identification canonical.

Return to opposite positions using $Y=\partial_X$ with the usual trace transpose, so its $Q$ projection is $B^t$. Its derivatives are $-X$ with that transpose. The remaining exchange from $Y$ to the mixed polarization therefore uses the **inverse** sign of (GP1) on the $P$-rows. The normal equations for the part of $Y$ over $B^t$ are the free translation equations of the just identified pullback, by the computation in GP2 read backwards. The product in these coordinates is $-D^t$ with the forward convention of (GP1). Consequently the opposite graph module is $\mathcal J$ under the change
$$
                          Z'\ =-Z^t .
$$
This also follows by pairing $D$ with $Z$ and $-D^t$ with $-Z^t$ in the two Fourier changes. The scalar of the column action computed from the opposite positions is $(l-n/2)\operatorname{tr}$ on the **dual** column space. It equals (GP2) in the original coordinates, so constant sections use the same corrected action throughout. The block orthogonal group has kept its original operators on all vectors. No orientation character is introduced by the two substitutions.

In particular the opposite position module meets the open of nondegenerate rank-$l$ images, since $\det(1+Z^t Z)=\det(1+ZZ^t)$ and the graph module is nonzero at zero. At that graph the $H$- and $B'$-modules are identical. The roles of $P$ and $Q$ are exchanged, and the domain sign also reverses, so the **ordered** smaller pair is unchanged. This proves statement 2.

## GP5. The rank test in product coordinates

The mixed open in GP4 forces
$$
                     \operatorname{rank}D\ge k+l-r=n-r
 \tag{GP6}
$$
since $\ker A$ has dimension $r-k$ and $B$ has rank $l$. In particular the coordinate support of $\mathcal R$ meets this rank range by (GP3). This applies when $r<n$ as well. It does not require the product to have maximal possible rank. If $n-r>\min(k,l)$, the two projected maxima cannot both occur.

If $k=0$ the only graph variable has zero columns and (GP1) exchanges every row. Its normal kernel becomes the constant kernel of all the new derivatives, as for a delta module at zero. If $k=r$ the coordinates $F$ are empty. The trace in (GP4) then comes entirely from the moving frame. These checks also explain why the factor in (GP4) is $n-r$, independent of the chosen polarization.

For [#494](https://github.com/jiajunma/unipotentrepn/issues/494) take `BMSZ.AC.PacketDescent.projected_orbit`, `graph_module` and `graph_trace`. For [#495](https://github.com/jiajunma/unipotentrepn/issues/495) take `mixed_graph_exchange` and `complementary_fibre`. The comparison uses the **two coordinate ranks**. It does not assume that the original associated cycle has terms over both dense projections.
