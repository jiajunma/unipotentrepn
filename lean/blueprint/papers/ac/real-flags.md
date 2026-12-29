# A real linear packet in orthogonal flag coordinates

[AC companion](README.md) · [#612](https://github.com/jiajunma/unipotentrepn/issues/612) · [#613](https://github.com/jiajunma/unipotentrepn/issues/613) · [#615](https://github.com/jiajunma/unipotentrepn/issues/615) · [Counting v4 2.12 and 7.4](https://arxiv.org/abs/2205.05266v4) · [Matrix reduction](type-a-minors.md) · [Derivative columns](derivative-columns.md)

Let $\mathfrak g=\mathfrak{gl}_N(\mathbf C)$, $K=\mathrm O(V_0)$ for a complex symmetric space of dimension $N$. This is the real GL pair of [A1](linear.md#a1-the-four-matrix-pairs). Let $c$ consist of the dual row lengths, arranged first by parity into at most two lists, each weakly decreasing. Put $n_i=\sum_{j>i}c_j$, $0\le i\le s$, and $\lambda=\coprod_j\rho_{c_j}$. Take an arbitrary simple pair module $M$ killed by $I_\lambda$. We attach a finite table and signs to it. The table and signs determine $M$ and satisfy restrictive inequalities. The proof keeps the entire orthogonal group, including when forgetting it splits the module. At $N=0$ there is just the scalar module and the empty table.

## RO1. Relative position of a flag and its perpendicular

Take any descending flag $F_0=V_0\supset F_1\supset\cdots\supset F_s=0$. Write $\eta_i=\dim F_{i-1}-\dim F_i$. There is a splitting into spaces $V_{ij}$ with
$$
       F_a=\bigoplus_{i>a,j}V_{ij},\qquad
       F_b^\perp=\bigoplus_{j\le b}\bigoplus_i V_{ij},
       \qquad
       V_{ij}\ \text{paired perfectly with }V_{ji}
$$
and zero other pairings. In particular $a_{ij}=\dim V_{ij}$ is a symmetric nonnegative integer matrix with row sums $\eta_i$. The ranks of the pairings $F_{i-1}\times F_{j-1}$ are the double suffix sums of $a$, so it is intrinsic. It determines the orbit under the full orthogonal group.

Here are a construction and the chart details used later. Work with a basis adapted to the flag and its invertible symmetric Gram matrix. Changes of basis are block lower triangular. At the last nonempty block split off a nonsingular part of the restricted form by a maximal symmetric pivot, using a constant change there first if needed. Subtract the orthogonal projections to this part from every other vector. The remaining radical $D$ of the last space pairs with the earlier blocks by a surjection onto $D^\vee$. Starting with the latest of those blocks select columns adding a basis of the corresponding successive images, changing basis within each block and subtracting multiples of later columns from earlier ones. With the dual basis on $D$, the selected columns pair by the identity and the rest by zero. Add multiples of $D$ to the selected columns to kill their mutual Gram matrix, using minus half that matrix. Add multiples of $D$ to the other earlier columns to make them perpendicular to the selected ones. These are all allowed flag changes. Remove the hyperbolic pairs and recurse on the remaining nonsingular space. This gives the displayed decomposition, also for repeated flag spaces. Standardizing the nonsingular diagonal forms shows transitivity for a given table.

For use with normal derivatives, allow the Gram matrix to vary. The first symmetric pivot leaves a symmetric Schur corner, set to zero as normal coordinates. For the rectangular pairing with $D$, at each block the entries remaining in the unselected rows and columns after the preceding pivots are independent coordinates, of which the rank condition sets the next Schur corner to zero. This is the ordinary elimination in [RC1](derivative-columns.md#rc1-arrow-hypotheses). With the pivot data fixed the earlier symmetric block is still arbitrary. Changing basis in it by the selected column operations is invertible. Its entries on the chosen columns and the cross terms give the parameters for the two additions of multiples of $D$. The remaining symmetric block is the next variable. This calculation on successive zero loci gives ambient coordinates as well. Keep the previously extracted normal coordinates, applying the same formulas on the other independent variables with those normal coordinates set to zero in the formulas. The inverse operations recover every block. All divisions are by units in the chosen charts.

To pass from forms to flags, use ordered frames first. The map from an invertible frame $g$ to $g^t B g$ has full differential, since the two terms can each give half the desired symmetric variation. Over a chart of invertible forms one can also choose frames by symmetric elimination and adjoining square roots of units. The remaining orthogonal factor has Cayley charts. On the other hand projection to flags is the product with the group of lower triangular block changes on each flag chart, by block elimination. Thus the same normal equations pulled back using any fixed local flag frame have independent differentials. Indeed their zero locus on all frames is unchanged by the free frame changes, which are tangent to it. Evaluation on a flag section therefore retains the full normal rank. They generate the local reduced ideal. To see this with ordinary matrix coordinates, the pivot calculation gives the reduced vanishing ideal on the frame charts, and a section and the free triangular frame variable identify its restriction to the base. Equivalently take the independent equations together with complementary chart coordinates and invert their Jacobian. The dual vector fields commute since they commute on these coordinates and these differentials form a basis. They give the coordinates needed in DL2, with the same repeated commutator proof of its ordered normal expansion. The elimination gives local transporters by reversing the operations, adjoining only square roots of unit pivots. This verifies tangent surjectivity also for the action on flags.

The stabilizer preserves both filtrations. A matrix entry from $(i,j)$ to $(i',j')$ requires $i'\ge i$ and $j'\le j$. Its diagonal actions give the quotient
$$
        \prod_i\mathrm O(V_{ii})\ \times\
        \prod_{i<j}\mathrm{GL}(V_{ij})
 \tag{RO1}
$$
with the inverse transpose on a partner. The splitting supplies a section. The kernel is unitriangular by ordering the slots by $i-j$. Its finite logarithm is skew and preserves the filtrations, since adjoint takes the matrix to its inverse. Exponentiating scalar multiples of the logarithm shows that zero differential forces trivial action on this kernel.

## RO2. A simple on the ordered chain and two open tests

Use $V_i$ of dimensions $n_i$ with $V_s=0$, arrows $X_i:V_i\to V_{i-1}$, opposite derivatives $Y_i$ and the internal group $L=\prod_{0<i<s}\mathrm{GL}(V_i)$. The strict quotient of [AM1](type-a-minors.md#am1-a-strict-quotient-in-doubled-word-degree) applies in this order. Indeed the nonvanishing test, central identity and contraction calculation work in any order. Only the later identification of the power ranks in AM3 used a decreasing list. Form the left module $Q\otimes_D M$ there, with the original $K\times L$ action. Divide by the sum of proper **equivariant** submodules as in [AQ4](quiver.md#aq4-lifting-a-simple-module-and-recovering-it). The proper ones have zero $L$-invariants by pair simplicity, and averaging is exact. Thus the quotient $W$ is simple equivariantly and the invariant space recovers $M$. Its original derivative is the symmetrized action on the Weyl algebra.

At each internal vertex multiply the group action by the character
$$
                 \det^{(n_{i+1}-n_{i-1})/2}.
$$
When a half-integer occurs, pull back the original action to the determinant cover before multiplying. The trace of the orthogonal action is zero. This gives ordinary pullback differentials, as in [UR2](ordered-chain.md#ur2-deck-signs-and-a-stabilizer-obstruction). There is at most one determinant cover, at the transition $m$ between the parities. Its deck element acts by minus one. At every other vertex one has the ordinary general linear action. Full exchange of the arrows with their reverse derivatives, followed by transpose, preserves these bits. Correct the strong action by the ordinary determinant of [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange) on exchange. In the original convention the symmetrized operators are transported exactly.

There are finitely many position orbits also **before** knowing any ranks. By [X1](weyl-orbits.md#x1-the-two-spaces-of-arrows), $F_i=\operatorname{im}(X_1\cdots X_i)$ at the outside is a descending flag. After splitting its used subchain, the remaining intervals $[i,j]$, $1\le i\le j<s$, have one-dimensional slots at just those vertices. Their numbers and the flag orbit suffice by lifting adapted bases. For the charts first use the full outside general linear orbit in [X2](weyl-orbits.md#x2-orbit-charts-inside-ambient-affine-charts). On this orbit projection to the flag is a product locally. Move its flag to a fixed one by triangular pivot frames, acting only on the first arrow. The fibre consists of the internal changes of basis of the fixed model by the interval construction. The flag coordinates have independent differentials along the orbit since the outside general linear action covers their tangent space. One may take the remaining coordinates by a complementary invertible Jacobian as in RO1. Impose the independent flag equations there. The transports of RO1 extend to transports of the chain by lifting the adapted bases and the unused intervals on the pivots of X2. This gives the orbit charts of DL3. In particular for a nonzero equivariant simple there is one dense full orbit in its position support, by the ordinary isotypic argument of RC1. Work also with the analogous assertion after exchange.

Scaling one unused interval fixes a point on this dense orbit. After normal division the stabilizer differential is zero. Pulling that torus back by squaring proves as in UR2 that
$$
                c_i+c_{j+1}\equiv0\pmod2.
$$
Indeed the internal cover bits sum over the scaled slots and telescope to this value. By the chosen order $c_i\ge c_{j+1}$. With $\eta_i$ the actual flag drops, counting the unused slots at consecutive vertices gives
$$
  \eta-c=\sum_{[i,j]}(\mathbf e_i-\mathbf e_{j+1}),
  \qquad
  \sum_i\eta_i^2-\sum_i c_i^2
     =2\sum_{[i,j]}(c_i-c_{j+1})+\|\eta-c\|^2 .
$$
The difference is strictly positive if any interval is present, by its first start.

Here is the ordinary-module check needed to exclude that strict inequality. Both the simple pair module $M$ and the equivariantly simple $W$ are finite sums of ordinary simples by the component argument of [OQ2](coupled.md#oq2-simple-equivariant-recovery). In particular, take a simple **Lie** summand of $M$. Its projection to some ordinary Weyl summand of $W$ is nonzero, hence injective. The projection commutes with all Lie letters acting through the Weyl algebra, so this image is still killed by the internal symmetrized actions. The chosen Weyl summand has the same interval list and flag drops on its dense position orbit as the full equivariant module. The central lower estimate of [A4](linear.md#a4-the-two-comparisons-of-support) applies to the annihilator of this Lie summand itself. Thus its cumulative word growth exponent is at least $N^2-\sum c_i^2$. The one-chart estimate [UR4–UR5](ordered-chain.md#ur4-the-action-at-one-normal-order) bounds it above by $N^2-\sum\eta_i^2$. Its hypotheses concern the **unsplit** outside general linear orbit meeting the support and containing that support in its closure, with the stated flag drops. They hold by the interval calculation. We conclude that there are no unused intervals.

The transposed exchanged chain satisfies the same conditions. In particular the image of that Lie summand still supplies the lower bound since the outside action changes by negative transpose, preserving word levels. Repeating the argument proves both claims
$$
     \text{all }X_i\text{ injective on a dense position open},
   \qquad
     \text{all }Y_i\text{ surjective on a dense exchanged open}.
 \tag{RO2}
$$
Simplicity after forgetting $K$ was never required.

## RO3. Pairings of the same parity and the bits

In (RO1) each used $V_i$ identifies with $F_i$. The internal basis changes at a stabilizer are now uniquely prescribed by the outside element. If both parities occur and $a_{jk}>0$ with $j\le m<k$, scale one of these paired basis vectors and inversely scale its dual. Exactly one is in $F_m$. The lift by squaring of this torus would act on the normal-divided fibre trivially by its zero differential and at $-1$ by the deck sign. This contradiction excludes $a_{jk}>0$. Thus the table is the union of its two parity tables.

Consequently $F_m$ is nondegenerate, and the extra root on the stabilizer is precisely
$$
                    z^2=\det(g|_{F_m})\in\{1,-1\}.
$$
The character $z$ on this preimage has zero differential and removes the deck sign. Use no such factor at a single parity. Divide the normal-kernel fibre by the determinant of its normal space and by $z$ when present. What remains on (RO1) is a line with one possible bit $\sigma_j$ at each $a_{jj}>0$. Indeed the kernel acts trivially by RO1, the general linear factors are connected, and the orthogonal factors act by commuting sign involutions. Any character subspace is invariant and hence is the full fibre by DL3. The resulting map
$$
                 M\longmapsto (a,\sigma)
 \tag{RO3}
$$
is injective on isomorphism classes. The table recovers the orbit including the internal frames up to the group action. Multiplying back the specified characters recovers the entire stabilizer representation. By DL3 this recovers the differential module on the orbit open and by DL1 its simple equivariant extension. Undo the fixed internal twists and take the original $L$-invariants to recover $M$ with its compact action.

## RO4. Delete one cut inside a parity list

Fix $i$ with $c_i,c_{i+1}$ of the same parity. The internal group on $V_i$ is ordinary in the strong convention. Set
$$
               R=\mathbf C^{c_{i+1}},\qquad T=F_{i-1}/F_{i+1}.
$$
The coarser flag forgets $F_i$. We produce an arrow from $R$ to $T$ with both tests of [RC1](derivative-columns.md#rc1-arrow-hypotheses).

First keep $X_{i+1}$ as position and fix its injection at the standard inclusion $V_{i+1}\to V_i=V_{i+1}\oplus R$. At the terminal zero space this is vacuous. This change uses the transitive frame of $\mathrm{GL}(V_i)$ with a pivot completion and has zero normal space. The other group actions on the coefficients are the original changes of basis. By DL3 the fibre is simple for its coefficient algebra and stabilizer. Write
$$
                X_i=(J,C):V_{i+1}\oplus R\longrightarrow V_{i-1}.
$$
The stabilizer on $V_i$ uses block matrices $\left(\begin{smallmatrix}h&H\\0&k\end{smallmatrix}\right)$, where $h$ is also the action on $V_{i+1}$. Its first block $J$ now forms the skipping arrow in the chain. The rank test for $Y_i$ survives on the fibre by [UD1](adjacent-unitary.md#ud1-keeping-position-tests-under-transport), since its entries commute with the frame positions. In particular the derivative matrix opposite $C$, its projection to $R$, attains rank $c_{i+1}$.

Next take as positions the coarser chain with $J$ and all other surviving arrows except $C$. Its dense orbit is the coarser flag of the original dense orbit, with both adjacent slots merged. Indeed these commuting position projections have support the closure of the image of the original support. A polynomial vanishes on the projected support precisely when locally nilpotent, by DL1, and transport in the first frame gives the same tests by UD1. The projection is equivariant, so the image of the dense orbit is dense. Apply RO1 and DL3 again, with coefficients in the Weyl algebra of $C$. Use $H=0$ in the transporting subgroup. The omitted connected shears preserve any ordinary submodule because their infinitesimal operators are Weyl words. The $C$ derivative test still holds. On the position side the columns of $C$ modulo $\operatorname{im}J$ are independent, with their image in $T$ the position of $F_i/F_{i+1}$ within the coarser flag. These tests are understood on the corresponding dense orbits.

The missing block $H$ acts at this base by translations $C\mapsto C-JH$ and fills all entries in $\operatorname{im}J$. Its differential is just this translation field, with zero normal contribution because it fixes the coarser positions. The common derivative kernel removes these polynomial variables as in RC3. The quotient positions are $X:R\to T$ after identifying $V_{i-1}$ with $F_{i-1}$. Their opposite derivatives still attain rank $c_{i+1}$ since any derivative minor involving a removed column lowers the polynomial degree. Thus the two tests hold. This argument explains why the adjacent blocks were taken in this order. The full reverse test was first projected to rows commuting with $J$.

## RO5. The induced group on the merged slot

In the coarser table write $I$ for the merged index $\{i,i+1\}$. Use the splitting of RO1 with
$$
  T=\bigoplus_j U_j,\qquad U_j=V_{I,j},\qquad M_*=U_I=V_{I,I}.
$$
Here a merged slot is the sum of all its refined slots and $j$ runs in increasing order, including $I$. The image of the coarser stabilizer on $T$ is the **whole** group $Q$ of RC1, with its only orthogonal condition on $M_*$. The triangular containment follows from RO1, which also gives all the diagonal factors. For $k<l$ take any $A:U_l\to U_k$ extended by zero on the other slots in $V_0$. The adjoint $A^*$ goes from $V_{k,I}$ to $V_{l,I}$. Thus $A-A^*$ preserves the coarse flag, is skew, and induces just $A$ on the subquotient $T$. Indeed if $k=I$ the adjoint has image in a later first slot, and if $l=I$ it has source in an earlier first slot. If neither equals $I$, neither end of the adjoint has first index $I$. The cube of $A-A^*$ is zero, since the two possible arrows join in at most one slot. Its exponential therefore supplies exactly the elementary upper shear on $T$. Eliminating the upper blocks in order also gives a regular lift of elements of $Q$ by products of these shears and the block diagonal section.

We justify the strong action and simplicity needed for RC1. On the stabilizer at the coarser chain divide out its normal determinant, and divide by $z$ of RO3 when present. This is allowed since the omitted cut is away from $m$ and the nondegenerate space $F_m$ is still fixed. In particular the latter division has zero differential and kills the deck action. Now the differential on $C$ is the ordinary pullback field. It preserves the translation derivative kernel in RO4 since it preserves $\operatorname{im}J$. On this kernel any term differentiating the removed entries gives zero. The remaining field is exactly that on $X$ for $Q\times\mathrm{GL}(R)$.

The kernel of the coarser stabilizer map to $Q$ has the unitriangular kernel of the diagonal maps subject to acting trivially on $T$, and the general linear and orthogonal factors entirely outside $I$. Indeed the other diagonal factors are prescribed on $T$ and the remote block diagonal factors act trivially there. The logarithm argument still applies with the zero condition on $T$. Thus on the translation derivative kernel there remain at most determinant signs of the remote orthogonal factors. These signs extend to the entire coarser stabilizer by the diagonal maps in RO1. Each joint eigenspace is stable under that stabilizer and the surviving Weyl algebra. Adjoining the polynomial variables gives an invariant submodule for the full coefficient algebra. In detail, the group changes the polynomial generators by invertible linear substitutions plus terms in the surviving positions, so it preserves the span generated from a stable subspace. The omitted translations also preserve it. Simplicity in RO4 forces just one joint character. Remove it using its extension. The resulting action factors through $Q\times\mathrm{GL}(R)$, is algebraic by the explicit lifts, and is equivariantly simple by the same submodule argument.

Finally take the point in the refined splitting. On the nondegenerate part of the $M_*$ image one can act by $\mathrm O(V_{i+1,i+1})$, with the matching block of $\mathrm{GL}(R)$. On the unused nondegenerate part act by $\mathrm O(V_{ii})$. Both actions have lifts on the original chain using just these ambient orthogonal transformations and their prescribed restrictions to the internal spaces. The removed remote signs are trivial there. The determinants of the base and vertical normal spaces multiply to that of the full normal space, by the exact sequence of tangent quotients on a transporter chart. Both the open frame and the translation directions are free, with no normal term. One can also take the two successive normal kernels together, since on the chart their equations together generate the full reduced ideal. The character $z$ is the same in both divisions. Consequently the two bits in RC1 are exactly
$$
                          \alpha=\sigma_{i+1},\qquad \beta=\sigma_i
$$
on the nonzero factors. In particular no determinant of a free frame contributes here.

## RO6. Inequalities in one parity

Put $t_i=a_{ii}$, $u=a_{i,i+1}$ and
$$
          P_{ij}=\sum_{l\ge j}a_{il}.
$$
The split image in $T$ of $F_i/F_{i+1}$ has counts $b_j=a_{i+1,j}$ on the outside blocks, of total sizes $a_{ij}+a_{i+1,j}$. Its count in $M_*$ is $b=t_{i+1}+u$. The latter block has dimension $t_i+t_{i+1}+2u$. Its image has radical the $u$ paired directions $V_{i+1,i}$, Gram rank $t=t_{i+1}$, and residual nondegenerate space of dimension $t_i$. These are the dense orbit data in RO4 by the projection and transporter construction there.

For an outside block $j$ the last-block counts $a,a'$ of [RC5](derivative-columns.md#rc5-the-two-inequalities) are $P_{i+1,j+1},P_{i,j+1}$ respectively. For the central block they are $P_{i+1,i+2},P_{i,i+2}$. Substitution proves
$$
\begin{aligned}
          P_{i+1,j} &\le P_{i,j+1} &&(j<i\text{ or }j>i+1),\\
 P_{i+1,i}-P_{i,i+1}
      &=P_{i+1,i+1}-P_{i,i+2}\ \le 1 .
\end{aligned}
 \tag{RO6}
$$
The equality of differences uses symmetry at $u$. A difference of $1$ requires $t_i t_{i+1}>0$ and
$$
                   \sigma_i+\sigma_{i+1}\not\equiv u\pmod2.
$$
All these assertions apply to a single parity table after discarding the other indices by RO3. For a last cut the zero terminal arrow makes no change to RO4. Zero target blocks can be retained in RC5, or one can merge the corresponding identical suffix sums.

For [#612](https://github.com/jiajunma/unipotentrepn/issues/612) take `BMSZ.AC.RealLinear.ordered_open`, `relative_table` and `fibre_recovery`. For [#613](https://github.com/jiajunma/unipotentrepn/issues/613) take `remove_cut`, `transport_bits` and `adjacent_bounds` in the same namespace. Only the necessary inequalities are used. The [finite walk count](marked-walks.md) needs no converse orbit construction.
