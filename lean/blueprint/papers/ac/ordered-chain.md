# Two open rank tests with the columns ordered by parity

[AC companion](README.md) · [#564](https://github.com/jiajunma/unipotentrepn/issues/564) · [#419](https://github.com/jiajunma/unipotentrepn/issues/419) · [#538](https://github.com/jiajunma/unipotentrepn/issues/538) · [Counting v4 7.6–7.7](https://arxiv.org/pdf/2205.05266v4#page=51) · [The reduction at one parity](quiver.md) · [Local differential modules](differential.md)

Take the unitary groups in [UJ1–UJ3](unitary-parity.md). In this chapter put the **good heights first**, then the bad heights, in weakly decreasing order **within each parity**. Write this reordered list as $c=(c_1,\ldots,c_s)$. Set
$$
    n_i=\sum_{j>i}c_j,\qquad
    N=n_0=p+q,\qquad
    \lambda=\coprod_j\rho_{c_j}.
$$
The character is unchanged by reordering. The sorted order still determines the orbit in [A2](linear.md#a2-the-nilpotent-orbits-on-the-slice). These are different uses of the list. The proof works in any order such that $i<j$ and $c_i\equiv c_j\bmod 2$ imply $c_i\ge c_j$.

Use spaces $V_i$ of dimensions $n_i$ including $V_s=0$, and set $V_0=P_+\oplus P_-$ with dimensions $p,q$. Use the Weyl algebra of the space $E$ of arrows
$$
      X_i:V_i\longrightarrow V_{i-1}
$$
with derivatives indexed by the opposite maps $Y_i$. Let $K$ be the actual compact complexification, $K^m$ its matrix image, $L=\prod_{0<i<s}\mathrm{GL}(V_i)$ and $G_0=\mathrm{GL}(V_0)$. We prove the following assertion.

Every simple pair module in the prescribed sector killed by $I_\lambda$ determines a simple Weyl module with a specified action on determinant covers. This assignment is injective on isomorphism classes. Its position support meets the open where **all** $X_i$ are injective. Its fully exchanged position support meets the open where **all** $Y_i$ are surjective. These are two separate assertions. No identification of conormal components across a parity change is used.

## UR1. The ordered lift

At $N=0$ use the scalar Weyl algebra and the prescribed seed. Assume $N>0$. Put $v(A)f(x)=d f_x(-Ax)$ for an infinitesimal linear action on $E$, and $\mu(A)=v(A)-\tfrac12\operatorname{tr}_E A$. Form the quotient by the **left** ideal of the internal actions and take its invariants,
$$
   Q=\mathcal W(E)/\mathcal W(E)\mu(\mathfrak l),\qquad D=Q^L .
$$
The proof of [AQ2–AQ3](quiver.md#aq2-the-reduction-is-nonzero-and-has-the-right-center) applies with one change. For the minors $p_i$ there, the function $f=\prod_{0<i<s}p_i^{n_{i+1}-n_{i-1}}$ is nonzero in the rational function field. Use the free quadratic algebra adjoining $w$ with $w^2=f$. Each coordinate partial extends by $\partial w=(\partial f)/(2w)$, since $w$ is a unit. The extensions commute since their commutator is a derivation killing the field and therefore killing $w$. They define the Weyl action. The internal pullback weight of $p_i$ is $\det h_i$. Thus $\mu(\mathfrak l)$ kills $w$ and $Q\ne0$. The central computation in (33) adds $\rho_{c_i}$ at arrow $i$ without using the order. Contractions in (34) give the same surjection
$$
     U(\mathfrak{gl}(V_0))\twoheadrightarrow D
                    \twoheadrightarrow U(\mathfrak{gl}(V_0))/I_\lambda .
$$
For the last map use that the kernel of the first map is proper over $\lambda$, and [Z1](trace.md#z1-central-projection-and-the-correct-ideal). All two-sided ideals here are stable under $G_0$.

For a simple $M$ as in the assertion put $Q\otimes_D M$ under the **original** action of $K\times L$ as in [AQ4](quiver.md#aq4-lifting-a-simple-module-and-recovering-it). Its differential is $\mu$, and its $L$-invariants are $M$ by the right $D$-linear projection obtained by averaging. Every Weyl submodule is stable under the group. Indeed the Lie operators are in the Weyl algebra, and all matrix groups here are connected. For the determinant root of a product, choose one positive-dimensional factor. Use the root and the other determinants to specify the first diagonal multiplier of this factor, leaving a special linear matrix. This gives coordinates by the remaining general linear factors, a nonzero scalar and a special linear matrix. Each group is generated or parametrized by tori and elementary one-parameter matrices. For the special linear part use row operations with paired diagonal scalings, replacing interchanges by signed interchanges. Lie stability implies group stability on each finite rational span by comparing polynomial or Laurent coefficients along these curves. Equivalently use paths through the identity and the differential equations in the finite span. The zero-dimensional cover, when taken separately, acts by a specified scalar.

A proper Weyl submodule has zero original $L$-invariants, since these would give a pair submodule of $M$ and $M$ generates. Their sum is still proper by averaging. The quotient by that sum is ordinary simple, say $W$, with $W^L=M$ for the original action. The original action and the outside operators recover $M$. We shall also use that $M$ is simple under $\mathfrak{gl}(V_0)$ alone. A Lie submodule is $K$-stable by the same connectedness argument. This assertion uses the actual compact group of the unitary pair.

## UR2. Deck signs and a stabilizer obstruction

On **each positive-dimensional vertex**, counting the two outside blocks separately, allow the determinant cover $(h,z)$ with $z^2=\det h$. At a zero-dimensional block use the trivial matrix group and retain any prescribed scalar deck value separately. Pull back the original action, using $z_+z_-$ for the genuine outside character when both blocks occur. Twist by the root powers of exponents $n_1$ at each outside block and $n_{i+1}-n_{i-1}$ at $i>0$. Take $n_1=0$ for a single column. This is **strong** equivariance, meaning differential $v$, since we added $\operatorname{tr}_E/2$. Its deck bits, in $\mathbf Z/2$, are
$$
       b_0=n_1+\delta\quad\text{on both signs},\qquad
       b_i=c_i+c_{i+1}\quad(0<i<s).
 \tag{UR1}
$$
A bit $b$ prescribes value $(-1)^b$. A zero bit gives an ordinary action of the matrix group by descent. The twists and pullbacks are fixed, and the map of covering groups onto the original groups is surjective, so recovering the original equivariance from the strong one is unambiguous. When using $W^L$ continue to take the original action.

On exchanging any invariant direct summand of the arrows with its dual, correct the strong action by the inverse determinant of that summand as in [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange). This is an ordinary matrix character and preserves all bits. The symmetrized operators $\mu$ are transported exactly, because the trace changes sign and the exchange of the two letters adds the old trace.

Here is the useful obstruction. Suppose the position support has a dense orbit with the charts of [X2](weyl-orbits.md#x2-orbit-charts-inside-ambient-affine-charts). Let $x$ belong to it. Consider a one-parameter subgroup fixing $x$ that has weight one on $r_v$ chosen coordinates of each vertex $v$ and zero on its remaining coordinates. Then
$$
                        \sum_v r_v b_v=0 \pmod 2 .
 \tag{UR2}
$$
Indeed the normal kernel at this orbit has a nonzero fibre by [DL2–DL3](differential.md#dl2-normal-derivatives) with scalar coefficient algebra. Its infinitesimal action for the stabilizer is the trace on the normal space. Pull the subgroup back along $t\mapsto t^2$, taking root $t^{r_v}$ at vertex $v$. All the weights of the fibre on this lifted torus equal twice the original integral normal trace, by Laurent expansion. In particular $t=-1$ acts trivially. On the module that element acts by $(-1)^{\sum r_v b_v}$, proving (UR2). The same argument works for weights $-1$ in place of some weights one.

## UR3. Forgetting the splitting

Let $\mathcal D$ be the dense $K^m\times L$ orbit of the position support of $W$. It exists by ordinary simplicity [DL1](differential.md#dl1-extension-from-an-open) and the finite orbit and chart proofs [X1–X2](weyl-orbits.md). The support is group-stable by equivariance, so irreducibility selects one dense orbit. Fix $x\in\mathcal D$. In $V_0$ put
$$
     F_i=\operatorname{im}(x_1\cdots x_i),\qquad
     F_0=V_0,\quad F_s=0,\qquad
     \eta_i=\dim F_{i-1}-\dim F_i .
$$
Allow repeated spaces in this decreasing flag. Use the decomposition of X1 into the subchain of inclusions $F_i\subset F_{i-1}$ and the remaining intervals $[i,j]$, $1\le i\le j<s$. An interval means one-dimensional slots with identity arrows between them and zero elsewhere. Scaling that one interval fixes $x$ and is identity at $V_0$. By (UR2) every such interval satisfies
$$
             0=b_i+\cdots+b_j=c_i+c_{j+1}\pmod2.
 \tag{UR3}
$$
Hence $c_i\ge c_{j+1}$. If $\mathbf e_i$ denotes the $i$th coordinate vector, comparison at each vertex gives
$$
      \eta=c+\sum_{[i,j]}(\mathbf e_i-\mathbf e_{j+1}) .
 \tag{UR4}
$$
Indeed the unused dimension at vertex $k$ is the number of those intervals containing $k$. Subtracting consecutive used dimensions gives (UR4). If the sum is nonempty, $\eta-c$ has a positive entry at the first start. Therefore
$$
       \sum_i\eta_i^2-\sum_i c_i^2
            =2\sum_{[i,j]}(c_i-c_{j+1})+\|\eta-c\|^2>0 .
 \tag{UR5}
$$
We now show the opposite inequality by the action on the original invariants. It is important here to use the larger orbit $S=(G_0\times L)x$, which remembers an ordinary flag at the outside. We have $\mathcal D\subset S$ and $\operatorname{Supp}_{E} W\subset\overline S$. No equivariance of $W$ for $G_0$ is assumed.

## UR4. The action at one normal order

We prove the following local estimate. Suppose an ordinary simple Weyl module admits a nonzero simple $\mathfrak{gl}(V_0)$-submodule $M$ for the symmetrized outside action, killed by $\mu(\mathfrak l)$. Assume that the position support lies in $\overline S$ and meets $S$ at $x$. Write $U_d$ for the word span of degree at most $d$. Then
$$
  \dim\operatorname{im}(U_d\to\operatorname{End}M)
        \le C(d+1)^{2r},\qquad
  r=\sum_{i<j}\eta_i\eta_j=\dim(G_0/P_F),
 \tag{UR6}
$$
where $P_F$ is the flag stabilizer at $x$. We will use only one chart of the flag and the ordered parabolic monomials of [PJ1](parabolic-core.md#pj1-a-left-ideal-at-each-flag).

Apply X2 with the unsplit outside group to $S$. On a principal open through $x$ the orbit is $t=0$ in coordinates $(u,t)$ and has a regular transporter. The support there lies in that orbit since it lies in its closure. Localization injects $W$ by DL1. Every vector after localization has finite normal order by DL2. If $I=(t)$, order at most $m$ means killed by $I^{m+1}$. The order layers are preserved by $\mu(\mathfrak{gl}(V_0)\oplus\mathfrak l)$, since the corresponding fields preserve $I$. The least $m$ for which $M$ meets order at most $m$ nontrivially thus embeds all of $M$ in the order-$m$ layer, by simplicity. There is no specialization of a vector of $M$ at a position point in this argument.

Write $J$ for the kernel of $I$ on the localized Weyl module, and $\mathcal N$ for the **normal** bundle of $S$ in $E$ on the chart. The layer identifies with
$$
                        \operatorname{Sym}^m\mathcal N\otimes J
 \tag{UR7}
$$
over the functions on $S$. In coordinates this sends a monomial in the normal frame to the corresponding $\partial_t^\alpha$ on $J$, modulo smaller orders. The ordered expansion of DL2 proves the assertion since the coordinate $t_i$ lowers the corresponding exponent with coefficient $-\alpha_i$. The chain rule modulo smaller orders also proves the normal change of frame. Indeed tangential derivative factors have lower normal order, and any derivative hitting a coefficient lowers the number of surviving normal derivatives.

We need one rule for operators on (UR7). Take a regular linear combination $A(y)$ of constant Lie letters in $\mathfrak{gl}(V_0)\oplus\mathfrak l$ for $y$ in this orbit chart. Keep all its coefficients **on the left** of the operators $\mu$. If $A(y)y=0$ identically, the resulting operator on the layer acts on the first factor by
$$
 d\operatorname{Sym}^m(A(y)|_{\mathcal N_y})
    +\left(\operatorname{tr}_{\mathcal N_y} A(y)
                  -\tfrac12\operatorname{tr}_E A(y)\right)1 .
 \tag{UR8}
$$
Here $d\operatorname{Sym}^m$ sums the action over the $m$ slots. It acts by zero at $m=0$. Formula (UR8) tensored with the identity makes sense even if $J$ is supported on a smaller set. To check it write a field as $\sum a_i\partial_{u_i}+\sum b_j\partial_{t_j}$. On $J$ the tangential terms cancel in the combination by the stabilizer condition, leaving $-\sum_j\partial_{t_j}b_j$ along $t=0$ by (DL2). On each normal derivative the commutator contributes $-\sum_j(\partial_{t_i}b_j)\partial_{t_j}$ for the $i$th slot, with derivatives of coefficients in further commutations contributing lower order. For the combined letter fixing $y$ the normal part of the linearization of the pullback field, with the letter held constant, is $-A(y)|_{\mathcal N_y}$. This gives both positive terms in (UR8). The scalar shift comes from $\mu$. All identities of coefficients are checked on the smooth orbit chart. Coefficients can be lifted arbitrarily from the chart to act on the layer since $I$ kills this layer. In particular there is no derivative of a varying Lie letter in (UR8).

## UR5. Counting the operators

Choose a basis adapted to the flag at $x$. The opposite unipotent matrices $g(z)$ give the flag chart through that flag by block elimination in PJ1. The diagonal blocks have sizes $\eta_i$ in flag order, omitting zeros, and the free strictly opposite entries are the $r$ coordinates $z$. Both $g(z)$ and its inverse are polynomial by the finite triangular geometric series. Shrink the principal open of UR4 through $x$ so that the flags of the points $y$ on $S$ there lie in this chart. Write them as $g(z(y))F$. Their coordinates are regular by elimination on fixed minors. Shrinking can be done before choosing $m$.

Every $a\in P_F$ lifts to a stabilizer element $(a,\ell(a))$ of $x$. In the interval decomposition of UR3 let it act by $a|_{F_i}$ on the used part of each internal space, and by the identity on the remaining intervals. This gives a regular homomorphism. The stabilizer Lie map uses zero on the remaining intervals and will be denoted by $(A,\ell_*(A))$. Modify the transporter of X2 from $x$ to $y$ so that it is
$$
                       H(y)=(g(z(y)),h(y)).
$$
Indeed if its outside component is $g'$, multiply on the right by the lift of $(g')^{-1}g(z(y))\in P_F$. Use $H(y)$ to trivialize the finite rank bundle $\operatorname{Sym}^m\mathcal N$ in (UR7).

For each $A\in\mathfrak p_F$ the letter $\operatorname{Ad} H(y)(A,\ell_*(A))$ fixes $y$. Its internal part kills the image of $M$ when the coefficients are on the left, since $\mu(\mathfrak l)M=0$. Consequently, on that image,
$$
        \mu\big(\operatorname{Ad}g(z(y))A\big)_{\rm left}
                      =C_A\otimes1 ,
 \tag{UR9}
$$
where $C_A$ is the **constant matrix** (UR8) at $x$ for the lifted letter. This follows because the normal linear maps at $y$ and $x$ are conjugate by $H(y)$ and both trace terms are conjugation invariant. The notation on the left means to expand in fixed Lie letters and place their varying coefficients entirely to the left.

Here is the word count, with the order of multiplication made explicit. Take any constant word $w$ of length at most $d$.

1. With $z$ an independent tuple of indeterminates, expand $\operatorname{Ad}(g(z)^{-1})w$ in the ordered PBW basis with the parabolic letters **first** and the opposite letters last. Each coefficient is a polynomial of degree at most $C_0d$. The entries of the changed letters have uniformly bounded degree, and ordering is a constant linear operation on words of length at most $d$.
2. Apply $\operatorname{Ad}g(z)$ back. The opposite Lie algebra is preserved by the opposite unipotent group. Reexpand those last words in a fixed ordered opposite basis. Their coefficients cost at most a further $C_0d$ in degree. The result is an identity over the polynomial ring expressing $w$ as a sum of terms
   $$
      f(z)\,(\operatorname{Ad}g(z)A_1)\cdots
             (\operatorname{Ad}g(z)A_k)D^\beta ,
              \qquad |\beta|\le d,\quad \deg f\le 2C_0 d ,
   $$
   where $A_i$ are fixed parabolic letters and $D^\beta$ an ordered opposite monomial.
3. Expand the variable letters into constant words before substituting $z=z(y)$. Apply the linear rule sending a polynomial times a constant word to the polynomial multiplication **after** the word acts on the layer. This rule need not respect multiplication. It preserves the displayed equality by linearity. Remove the leftmost changed letter by (UR9). In fact for each **constant** right subword its image of a vector of $M$ is again in $M$. Apply (UR9) to that vector, then move the remaining scalar coefficients past $C_{A_1}$. Repeat from the left. The resulting term acts by
   $$
         f(z(y))\,(C_{A_1}\cdots C_{A_k}\otimes 1)\,
                            \mu(D^\beta)|_M
   $$
   in the fixed trivialization. This explains why derivatives never fall on the changing frame in this count.

The space of the constant matrices has bounded dimension. The scalar polynomials have dimension at most $\binom{2C_0d+r}{r}$, and the opposite monomials number at most $\binom{d+r}{r}$. Their products span the operators from $M$ to (UR7) in question. The inclusion of $M$ is injective, so this bounds the dimension of the original operators on $M$. This proves (UR6), including $r=0$. The calculation is a single-chart version of the parabolic word estimate. It needs neither finiteness of all projective sections nor a characteristic support computation.

## UR6. Both orientations

Apply (UR6) to the module of UR1 with its original invariants. By the central lower estimate of [A4](linear.md#a4-the-two-comparisons-of-support) for the annihilator of $M$, the word growth is at least a positive constant times
$$
                       (d+1)^{N^2-\sum_i c_i^2}.
$$
Indeed take independent coordinates of a component of that dimension or greater and count their monomials up to degree $d$ as in [N1](detection.md#n1-the-two-estimates). The exponent is unchanged by the ordering in this chapter. On the other hand $2r=N^2-\sum_i\eta_i^2$. Comparing exponents as $d$ increases rules out (UR5). Thus there are no unused intervals. All $X_i$ are injective at the chosen dense point.

Exchange all arrows and transpose them, so the new positions are the signed transposes of $Y_i$ on the dual vertex spaces. The matrix groups are identified by inverse transpose, with the root inverted. The bits of UR2 are unchanged. The original internal invariants are still killed by their symmetrized internal operators. Their outside Lie action is transported by negative transpose, which preserves the word filtration and therefore the lower growth estimate. They are still Lie simple. Apply UR2–UR5 to this orientation. It follows that the $Y_i$ are all surjective at a dense point of the exchanged support.

For example with $c=(1,2,2)$ ordered good first at $N=5$ in the linear sector, the power ranks coming from the sorted list $(2,2,1)$ cannot be read off from the reordered intermediate dimensions $4,2$. Already the first power at the top has rank three, strictly below four. The interval $[1,1]$ is excluded by (UR3), as is $[1,2]$. The remaining possible interval $[2,2]$ shifts a box between equal heights. Even a single such shift increases the sum of squares by two, contradicting (UR6). A chain with no arrows always meets the two empty tests.

For [#564](https://github.com/jiajunma/unipotentrepn/issues/564) take `BMSZ.AC.MixedUnitary.ordered_lift`, `flag_dimension_bound`, `no_unused_interval` and `both_open_tests`. For implementation, isolate the polynomial expansion over an independent scalar ring in UR5 from the linear substitution on operators. The latter uses (UR9) only on the original invariant subspace and on its images under constant words. This separation also allows a module with nontrivial torsion on the flag chart.
