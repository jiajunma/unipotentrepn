# A simultaneous rank test for one general linear vertex

[AC companion](README.md) · [#459](https://github.com/jiajunma/unipotentrepn/issues/459) · [#461](https://github.com/jiajunma/unipotentrepn/issues/461) · [Local differential modules](differential.md)

Let $R,V$ be complex vector spaces of dimensions $r,n$. Use the Weyl algebra of $\operatorname{Hom}(R,V)$ with a commuting coefficient algebra $B$ as in DL1. Suppose $N$ is ordinary simple and carries the algebraic action of $\mathrm{GL}(R)$ acting on positions by right inverse, trivially on $B$, with differential equal to the pullback vector field. A determinant twist or a genuine twist removing a constant half trace is allowed. Let
$$
 k=\max\operatorname{rank} X,\qquad l=\max\operatorname{rank} Y
$$
on its coordinate support and the coordinate support of its Fourier exchange, respectively. Thus $Y:V\to R$. Signs on exchanged coordinates do not affect these maxima.

## MR1. Statement

We claim
$$
                         k+l\le n .
 \tag{MR}
$$
More precisely, if $a+b=n$, $k\ge a$ and $l\ge b$, then $k=a$ and $l=b$. The assertion about maxima implies the inequality by taking $a=k$ and $b=n-k$ whenever $k+l\ge n$. In applications we know $a_0+b_0=n-d$ for $d=0,1$ and both ranks are attained at least up to $a_0,b_0$. Then at least one of $k=a_0$ or $l=b_0$ holds. Both hold when $d=0$. Nothing here requires a dense projection on each side of a given characteristic component.

## MR2. Commuting tests

Choose points of the two coordinate supports attaining $k,l$ separately. Split $V=P\oplus Q$ with $\dim P=a$ and $\dim Q=b$ so that at the first point $A=\operatorname{pr}_P X$ is onto and at the second $D=Y|_Q$ is injective. For the first, a generic $Q$ supplements the image, meaning their sum is $V$. For the second, a generic $Q$ meets the kernel trivially. Each condition is given by nonvanishing of some minor of a basis matrix for $V$ and holds for at least one basis by the rank bounds. The two nonempty opens intersect since the product of the two nonzero polynomials and the basis determinant is nonzero.

Now exchange only the $Q$-rows of $X$. The positions are $(A,D)$ with
$$
             R\xrightarrow{A}P,\qquad Q\xrightarrow{D}R.
$$
The $\mathrm{GL}(R)$-action on the position space is $(A,D)\mapsto(Ag^{-1},gD)$, with pullback differential on the module after the determinant correction in [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange). Indeed a matrix trace is added on interchanging two letters, and the correction is the corresponding integral power of the determinant. The mixed module is still simple. A witnessing minor in $A$ acts without local nilpotence, since that is a statement about the action of the polynomial on the unchanged vector space. So does a witnessing minor in $D$ by the full exchange test. They now commute. By irreducibility of the **mixed** coordinate support in [DL1](differential.md#dl1-extension-from-an-open) the two opens meet. This is the use of ordinary simplicity.

Set $C=AD:Q\to P$. On this joint open use the largest rank $c$ attained by $C$. Shrink by a nonzero $c$-minor of $C$ and an $a$-minor of $A$ at such a point. The higher minors vanish on the entire support by density. Use the convention that the empty minor is one.

## MR3. The directions invisible to the product

On the $A$ chart use a frame $g(A)$ of $R$ with $Ag(A)=(1,0)$, obtained by solving with the selected minor. Write
$$
               D=g(A)\binom{C}{Z},
               \qquad Z:Q\to R_0,\quad\dim R_0=r-a .
$$
All $Z$ are allowed in these coordinates before imposing injectivity, which says exactly that $Z|_{\ker C}$ is injective. In particular $b-c\le r-a$. On the $C$ chart write it as a block matrix with upper left block of size $c$ invertible. Use the remaining lower right block minus the product of the lower left block, inverse pivot and upper right block as normal coordinates $t$. This is a polynomial change with denominators in the selected minor. The reduced rank-$c$ chart is $t=0$, with all the other entries as coordinates $u$.

Pass to the normal kernel of [DL2](differential.md#dl2-normal-derivatives). The group preserves $C$ exactly, so the normal contribution is zero. Over a fixed rank-$c$ product the joint open is transitive. In coordinates with $A=(1,0)$ the action of its stabilizer on the lower part is
$$
                    Z\longmapsto LZ+HC,\qquad
        L\in\mathrm{GL}(R_0),\quad H:P\to R_0 .
$$
First match two injections on $\ker C$ by $L$. The difference then factors through $C$ and is supplied by $H$. For the stabilizer of a pair one needs $L$ to be the identity on $Z(\ker C)$, followed by prescribed values of $H$ on $\operatorname{im} C$ with its other columns free. The first group has a free off-diagonal block and a general linear group on a complement. Thus the stabilizer is connected. All the choices just made are regular using the pivot of $C$, a pivot of the restricted injection and bases completed by coordinate vectors. They work with the base variables $u$ present. Differentiating the formulas for the changes of frame also proves surjectivity onto each fibre tangent space.

Consequently the relative argument of [DL3](differential.md#dl3-fibre-over-a-transitive-orbit) identifies the normal kernel on the joint open with the pullback of a module on $u$ with coefficient algebra $B$. One can do this before restricting $A$ to its chart, since the chosen pivot of $C$ is invariant. In particular the pullback is trivial in the $Z$ variables. To see directly the product description in these variables, split $Q$ using the pivot of $C$. In the split basis the tested columns of $Z$ are a full frame with regular inverse-minor charts, and the other columns are free. The transports above make a vertical constant vector independent of the choice of completion since the stabilizer acts trivially. The vertical partials kill these vectors by the infinitesimal action. Differentiation in $u$ on the trivialization is compatible on overlaps by the product rule. This gives the pullback in ordinary coordinates as well.

## MR4. Crossing the missing minor

On the product chart in $A,C$ with **no** injection condition on $Z$, take the same module on $u$, extend by free normal derivatives in $t$, and take the ordinary polynomial module in $A,Z$ localized at the chosen $A$-minor. This is simple. Indeed the module on $u$ is simple, since any nonzero proper submodule would give a nonzero proper submodule on the joint open by the product description and normal derivatives. Restriction to any one injection-minor chart is faithful on this base module, by using a section with that pivot. It is a restriction of an ordinary simple module to a principal open and hence simple by DL1. Conversely submodules of the proposed extension are read on its normal kernel, then on its base by extracting polynomial coefficients as in DL1. Thus the assertion holds also with $B$ present. Derivatives in $t$ use the same coordinates $(A,C,Z)$ on the whole chart, so (DL1) identifies the two modules on the injection open. By ordinary uniqueness in DL1 the proposed extension is the actual simple module localized at the $A,C$ minors.

In this extension the entries of $\partial_Z$ act by ordinary differentiation on polynomials, locally nilpotently and jointly with a total degree bound per vector. Return to the commuting operators giving the **original** positions $X$. After multiplying the columns by $g(A)$ they take the form
$$
           Xg(A)=
           \begin{pmatrix}1&0\\ *&\pm\partial_Z^{\,t}\end{pmatrix},
$$
where matrix transposes use the row and column convention for the derivatives. Indeed the exchanged lower rows act by differentiation in $D$, and the change $D=g(A)(C,Z)^t$ in block notation gives precisely the derivatives in $C,Z$. No derivative in $A$ occurs. All entries in the displayed matrix commute and the starred entries preserve $Z$-degree. Every minor of size $a+1$ contains a derivative in $Z$ in each nonzero term. The same holds before the invertible column change. Hence such minors act locally nilpotently on the localized module. The map from the original mixed module to this localization is injective by simplicity. Even though the pivot of $C$ can involve exchanged variables, this injection intertwines the original Weyl letters. Therefore the same minors act locally nilpotently on the original vector space, giving $k\le a$ by the coordinate test.

Apply the argument to the fully exchanged simple module with $R^*,V^*$ in place of $R,V$, transposing the arrows. The two prescribed ranks are now $b,a$. This gives $l\le b$ and proves (MR).

**Checks.** When $r<n$ the product need not have full rank in either direction. The only size requirement in the fibre computation is $b-c\le r-a$, which is forced by the simultaneous frame. For instance $a=b=r=2$ forces $c=2$, while $a=b=2,r=3$ permits $c=1$. If $a=0$, the full injection chart extends to the polynomial module in all of $D$, forcing $k=0$. When $b=0$, use the exchanged statement. When $n=0$ all ranks vanish. For $a_0+b_0=n-1$ one can have either larger rank, and the argument does not choose between them.

For [#459](https://github.com/jiajunma/unipotentrepn/issues/459) use `BMSZ.AC.DualDescent.mixed_rank_open`, `complementary_ranks` and `residual_ranks`. The order of operations matters. Passing to two independent noncommuting localizations would give no joint support, and dropping the rank cut on $C$ would make the vertical stabilizer argument insufficient.
