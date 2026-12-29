# The direct proof by minors of the normalized induction formula

[AC companion](README.md) · [#415](https://github.com/jiajunma/unipotentrepn/issues/415) · [#17](https://github.com/jiajunma/unipotentrepn/issues/17) · [#335](https://github.com/jiajunma/unipotentrepn/issues/335) · [#336](https://github.com/jiajunma/unipotentrepn/issues/336) · [#347](https://github.com/jiajunma/unipotentrepn/issues/347) · [JAMS 9.5 and (9.38)](https://doi.org/10.1090/jams/1082) · [A05–A06](../../../../papers/BMSZ_correction.tex#L50)

**Main route for a port.** Start with [B1–B6](cycles.md), [S1–S4](specialization.md) and [C1–C7](compact.md). The only geometric constructions we need after that are Jordan chains and two explicit deformations of a chain. We prove the [insertion rule (I), (I′)](insertion.md#i1-the-insertion-rule) at arbitrary depth, the [full class formula (R)](stabilizer.md#r1-input-and-output) and hence the [six rows of (9.38)](signed.md#d5-the-complete-formula). This proof avoids both the incidence projection and completed local rings. It works on the compact-complex slice itself. The key point is to enlarge the lattice in the exceptional case, before specializing it.

## Y1. Three rank tests and one possible gap

Use $V,B,\epsilon,\eta,L,S,K,H,a$ of C1 and D1. Write $c'_j$ for the columns of the given complex source orbit and $r'_j=\sum_{i>j}c'_i$ for its ranks. As in I1 put
$$
 q=\#\{j:c'_j>\kappa\},\qquad b=\kappa-c'_{q+1},\qquad
 e=[\,\epsilon=(-1)^q\text{ and }b\text{ odd}\,].
$$
Use any positive $\kappa$ allowed in C1. The target bound has columns
$$
 c=(c'_1,\ldots,c'_q,\kappa+e,\kappa-e,c'_{q+1},\ldots)
$$
with trailing zeros removed, and write $r_i=\sum_{j>i}c_j$. In particular for $e=1$ there are exactly two chains of length $q+1$. The verification of the partition condition is in I1. For an empty source slice all source modules in the bound vanish. We may assume there is a point in the reduced source bound $Y'=\overline{\mathcal O'}\cap\mathfrak p'$. For quaternionic types a **top** signed source requires all column heights even. The case where the slice contains only boundary points is addressed in Y5.

Let $Z$ be the reduced closure of
$$
 Z^\times=\{(X,s): X=\operatorname{Ad}(k)(sa+y),\
       k\in K,\ y\in Y',\ s\ne0\}
 \subset \mathfrak p\times\mathbf A^1 .
$$
In its affine coordinate ring $A$ the element $s$ is regular, by density. Every polynomial identity on $Z^\times$ holds in $A$. On this family the middle block is nilpotent and the two outside blocks have eigenvalues $s,-s$ each of multiplicity $\kappa$. Thus for each $j\ge0$ we have
$$
 \begin{array}{rl}
 \operatorname{rank}X^j&\le r'_j+2\kappa,\\
 \operatorname{rank}X^j(X\pm s)&\le r'_j+\kappa,\\
 \operatorname{rank}X^j(X^2-s^2)&\le r'_j.
 \end{array}
 \tag{1}
$$
A scalar in a matrix expression multiplies the identity. Ranks over rings in this chapter always mean vanishing of the next minors.

At $s=0$ use the first bound up to $i=q$, the second at $i=q+1$ and the third above $q+1$. These give exactly $r_i$ except that at $i=q+1$ the middle bound gives $r_{q+1}+e$. For $e=1$, $B X^{q+1}$ is alternating and $r'_q+\kappa$ is odd, as $r'_{q+1}$ is even by the same symmetry and $b$ is odd. Hence the rank at a **complex point** is at most $r_{q+1}$. The full closure order of [the classical rank test](../../../CombUnipotent/AC/Boundary.lean) gives the support bound. Over a nonreduced ring the argument about parity of a numerical rank is insufficient. The missing minors in exactly this index are the subject of Y3.

## Y2. Why exact ranks over the ring suffice

We use the following local fact, also for the linear cases in A1. Fix a nilpotent matrix $x$ on a top orbit in the appropriate slice. At this point the equations of the slice and the vanishing of all $(r_i+1)$-minors of $X^i$ define the **reduced** compact-complex orbit locally. Here all higher powers can be replaced by the single eventual zero equation. A lower rank test is made by inverting a chosen nonzero minor at $x$.

We give the ring proof. Take the local ring of these equations at $x$. Each power has a split image of the required rank. Indeed by block elimination with a unit pivot minor the complementary block is zero exactly by the next minors. Kernels are direct summands and commute with reduction. Lift each chain generator of length $i$ into the kernel of the $i$th power. Project to its correct grading when appropriate. The chain vectors give a basis by the determinant modulo the maximal ideal. Thus an invertible transporter intertwines $x$ with the universal matrix $X$, and respects the grading. This suffices for the graded or ungraded general linear orbit. When a form is prescribed, the following corrects that transporter over a faithfully flat extension.

Pull the form back to the fixed chains. The transformation $x$ is skew, or self-adjoint in the linear cases of A1. For the longest length $d$ use the primitive matrix $(u,x^{d-1}v)$ on the chosen generators. It is invertible since it is so at the original point. Normalize it by congruence preserving the grading. If the signs pair, use dual bases. For alternating restrictions remove paired planes using unit pivots. For symmetric restrictions choose a vector of unit norm modulo the maximal ideal, orthogonalize by its invertible norm, and continue. The required square roots of unit norms are adjoined by monic equations $z^2=u$ with $u$ a unit. One can orthogonalize **before** adjoining them. This gives a finite free extension containing the original ring as the constant summand. The same procedure works for the restriction to each of the two graded spaces when they pair with themselves.

On the resulting length-$d$ chain span the Gram operator relative to the original model commutes with $x$ by adjointness and preserves the grading by the common multiplier. Its difference from one has image in $x$ times that span, by the primitive normalization. The difference is nilpotent. Apply the finite binomial inverse square root. The chain span is nondegenerate, and its perpendicular complement is graded and stable under the operator. Project the remaining chains to it. They form a basis there since the corresponding classes were a basis modulo the removed chain span. Repeat the calculation. In taking successive primitive forms, the nondegeneracy also follows from the perfect reverse diagonal on the longest remaining chains in every residue field. One may carry out the successive projections on the original ring before any basis normalization, as the span and its perpendicular projection are unchanged by a change of basis within that span.

This produces an actual isometry conjugating the two matrices over the indicated extension. A function vanishing on the compact-complex orbit pulls back to zero on the matrix group as a polynomial identity, since its coordinate ring is reduced by Cayley charts or general linear charts. Evaluate on the transporter and use injectivity of the scalar extension. Thus the function already vanishes in the local ring of the rank equations. This proves the fact. Equivalently, in a neighbourhood of the point these equations give the orbit with its reduced structure, since there are finitely many generators of its ideal. The same argument applies on each signed orbit by inverting the split rank tests. The cover of $K$ acts on these equations through its matrix quotient.

## Y3. Two opposite Schur complements

Suppose $e=1$, put $r=r_{q+1}$ and take any signed $x$ of the target shape. We first work on an ambient principal open about $(x,0)$, which might be disjoint from $Z$. Use the **fixed** decomposition $V=U\oplus D$ where $D=\ker x^{q+1}$ and $U$ is a complement obtained in the chain basis. Both are graded and stable under the diagonal subgroup $R$ of R1. Let $D_0\subset D$ be the two-dimensional space of **generators** of the chains of length exactly $q+1$. In this case
$$
 A_\pm=B X^{q+1}\pm s B X^q,\qquad A_-=-A_+^t .
$$
The first summand is alternating, the coefficient of $\pm s$ symmetric. The block on $U$ of each $A_\pm$ is invertible near the given point, since $D$ is the radical of $B x^{q+1}$ and $\dim U=r$. Write $C_\pm$ for their Schur complements on $D$, that is, the $DD$ block minus the product of the $DU$ block, the inverse $UU$ block and the $UD$ block. Allow the empty pivot at $r=0$. Put
$$
 J=\frac{C_+-C_-}{2s},\qquad L_0=\frac{C_++C_-}{2}.
$$
These are regular ambient matrices. For $J$ clear the two pivot denominators first. The numerator vanishes at $s=0$ as a polynomial in $X$, so it is divisible by $s$. We have $J^t=J$ and $L_0^t=-L_0$.

At $(x,0)$ the two off-diagonal blocks of $Bx^{q+1}$ vanish, so $J$ there is the restriction of $Bx^q$ to $D$. Its only nonzero block is the nondegenerate primitive symmetric form on $D_0$. Indeed shorter chains are killed by $x^q$. On a longer chain $D$ omits the generator, and the image of $x^q$ on $D$ pairs only with that missing generator. Invert also $\det J_{00}$, using $0$ as the index of $D_0$.

On $Z^\times$ in this chart each $C_\pm$ has rank at most one by the second line of (1) at $j=q$. Their difference has rank at least two by the unit minor. Thus their two column spaces span the column space of $J$, of dimension two. Since $L_0$ is alternating the same assertion for rows follows by transposition. With $W=J_{D0}J_{00}^{-1}$ and $W$ equal to the identity on the first two rows, this gives
$$
 J=WJ_{00}W^t,\qquad
 L_0=W\begin{pmatrix}0&c\\-c&0\end{pmatrix}W^t,\qquad
 c^2=-s^2\det J_{00}.
 \tag{2}
$$
Here $c$ is the upper off-diagonal entry of $(L_0)_{00}$. The last relation is the determinant of $(C_+)_{00}$, with the cross terms canceling by symmetry. Every equation of (2) holds on $Z$ in this chart by density. These arguments are pointwise on the dense reduced open. The resulting **identities of regular functions** are then used on modules.

Let $\mathfrak d\subset A$ be the ideal of all $(r+1)$-minors of $A_+$. It is stable under $K$ by bilinear congruence. In the chart it is generated by the entries of $C_+$, by invertible block elimination and expansion of minors. Define
$$
 A^+= A[\mathfrak d/s]\ \subseteq\ A[s^{-1}].
$$
Locally it is generated by $u=c/s$ alone. Indeed $C_+/s=J+L_0/s$ and (2) expresses each entry in terms of $u$. Conversely take the alternating part of the $00$ block. Thus
$$
 A^+=A+A u,\qquad u^2=-\det J_{00}
 \tag{3}
$$
in this chart. The equation is a spanning rule. We have yet to determine which roots occur at zero. All $(r+1)$-minors of $B X^{q+1}$ vanish modulo $s$ in $A^+$, since they agree there with those of $A_+$. This gives exactly the missing equations. For $e=0$ take $A^+=A$ from the outset.

## Y4. Which roots can occur

At $e=1$ a target signed point can occur only in an ordinary type. Indeed in quaternionic type $\kappa$ is even, so the inserted odd columns would contradict the even columns required in D1. Thus $\eta=\epsilon=(-1)^q$. On the whole slice $SX=-XS$ and $S^t B S=\eta B$, so $S^t A_+ S=-A_-$. Since the splitting is graded, the same relation holds for the Schur complements. In particular
$$
 S_D^t L_0 S_D=-L_0,\qquad S_D^t J S_D=J.
$$
If the two bottom signs in length $q+1$ agree, the two generator signs agree as well. Then $S$ acts as a scalar on $D_0$ and $c=0$. Equation (2) forces $s^2=0$ on the chart of $Z$, impossible for a nonzero ring since $s$ is regular. Hence this chart is empty. The two signs must be **split**.

For every remaining signed target point construct a path over $s$ as follows. The corresponding source diagram $A'$ is read by reversing (I′). In length $q$ when $q>0$ it has the target length-$q$ pair plus the length-$(q+2)$ pair and, when $e=1$, another split pair. Every longer source length is obtained by shortening the target by two. Shorter lengths are unchanged. For $q=0$ discard the rows that would have length zero. This is a valid diagram in the source signature. The ordinary shortenings preserve parity and each removes one sign of each kind. The two exceptional shortenings by one together also remove one of each sign. The number of ordinary shortened chains is $c_{q+2}=\kappa-e$. This proves the two dimension counts. The new split pair at length $q$ is permitted by D1. In quaternionic type only $e=0$ can arise at a signed top point, and sums of even counts stay even. These observations also show that a target with a surviving path cannot arise from a shape having no signed source top.

* On every chain of length $j\ge q+2$ use the algebra with relation $T^{j-2}(T^2-s^2)=0$ of [D3](signed.md#d3-deformations-inside-the-cartan-slice), with its indicated Gram correction. Its semisimple eigenvalues are $s,-s$ once each for $s\ne0$ and the primary part at zero has length $j-2$ with unchanged bottom sign.
* Keep chains of length at most $q$ unchanged. If $e=0$ there are no chains of length $q+1$.
* When $e=1$ use [the paired paths of I4](insertion.md#i4-a-single-exceptional-deformation) on the length-$(q+1)$ plane, choosing either order of the two primitive isotropic lines. In that construction $T^q(T-s)$ and $T^q(T+s)$ each remove one box. In positive remaining length the new bottoms are exchanged by the grading up to scalars, giving exactly one of each sign.

The paths lie in $\mathfrak p$, start at $x$, and for $s\ne0$ their zero-primary part has the indicated signed source. Matching the two opposite eigenspaces as in C5 shows they lie in $Z^\times$. In particular the union over all signed source points in the **bound** has been used here. The module assigned to a point can still be zero.

Each path lifts to $A^+$ at zero. In fact the generators $\mathfrak d$ vanish there and their values on the path are divisible by $s$. In (3) the two possible values of $u$ at zero are distinct and nonzero. Both are attained. Reflect in one of the two graded nonisotropic generator lines on $D_0$ and extend by the same transformation on the full pair of chains, acting trivially elsewhere. It fixes $x$, belongs to the matrix image of $R$ and interchanges the two isotropic lines. Congruence on $(L_0)_{00}$ multiplies $c$ by $-1$. Thus the two paths reach opposite roots. More generally $R$ acts on these roots by the determinant on the primitive plane. The deck kernel fixes them.

The argument so far also works on the full complex skew family using the full group in place of $K$ and omitting the grading test. In that setting both roots occur whenever $e=1$, by the same paired paths and a primitive reflection. This identifies the source of the factor two before imposing the signature.

## Y5. The reduced algebra over the top orbit

Restrict locally to the target top, inverting the lower minors chosen for the powers of $x$. In this paragraph let $B_0$ denote the local ring of the reduced compact-complex orbit at $x$. By Y1–Y3 every required upper minor vanishes in the special algebra $A^+/sA^+$, so Y2 gives a surjection onto that algebra from
$$
 B_0\quad (e=0),\qquad
 B_0[u]/(u^2+\det J_{00}|_{s=0})\quad(e=1)
 \tag{4}
$$
after localization in the old base at $x$. In the two-root case the determinant is a unit. The right-hand algebra is free with basis $1,u$. We claim these surjections are isomorphisms at the surviving points.

Here are details ensuring that a test on the closed fibre at **one** point is not used to infer injectivity on a local ring. Use the corresponding open orbit chart, shrinking around $x$ to impose the upper equations and signed ranks uniformly. This is possible by finite generation and Y2. Every closed orbit point in the chart is a compact-complex translate of $x$. The algebra $A^+$ is equivariant, since its generating minors form a stable span and $s$ is fixed. Y4 gives one point, or two distinct points, over $x$. Translation gives the same number over every closed point of this chart. In the two-point case the two points yield different values of the single generator $u$. Thus if $f+u g$ maps to zero, subtraction at the two values shows that $f$ and $g$ vanish everywhere on the chart, hence are zero by reducedness. The one-point case is the same test on $f$. This proves the claim on the chart and on localization.

In particular a reduced orbit with a strict upper bound in the source contributes no extra target top if the source has no point of its prescribed shape. For the full parabolic support statement, Y1 applied to the original lattice and the saturation comparison [P1–P7](annihilator.md) already suffice. Y5 is needed only for the sharper assertion about lengths.

## Y6. Enlarging the lattice and lifting a basis

Take one homogeneous reduced layer $N$ of the source symbol module, using the ideal of $Y'$. Choose a finite equivariant lattice
$$
 P\subset P^\times=(\mathbf C[K]\otimes N)^H[s,s^{-1}]
$$
for the action of C4. This is possible by C5 and S2. The module $P$ is over $A$ since $N$ is reduced over the source bound. Replace it by
$$
 P^+=
 \begin{cases}
 P,&e=0,\\
 P+s^{-1}\mathfrak d P,&e=1 .
 \end{cases}
$$
It remains finite over $A$, equivariant and embedded in $P^\times$. It has the same specialization **class** by [S2](specialization.md#s2-specialization-in-one-parameter). It need not give the same module at zero. Near any target top in the chart it equals $A^+P$ by (3), in particular it is a finite $A^+$-module there.

The central module $P^+/sP^+$ is a finite equivariant module on the reduced top orbit on restriction. Its underlying $B_0$-module is free locally. Indeed a finite module on a reduced homogeneous space is free on some nonempty open set by clearing denominators on an irreducible component away from the others. The translates cover. Alternatively use a maximal minor in a local finite presentation and the constant fibre dimension under translation. This argument applies also to the zero module.

It is locally free over (4) as well. For the only additional case let $u^2=d$ with $d$ a unit. If $Q$ is the central module, the surjection from the extension of scalars of its underlying $B_0$-module to $Q$ has **linear section over the quadratic algebra**
$$
 v\longmapsto \tfrac12(1\otimes v+u^{-1}\otimes u v).
$$
Indeed multiplying by $u$ on either side gives the same expression, using $u^2=d$. Thus $Q$ is a direct summand of a finite free module. At each local ring it is free, by lifting a basis modulo the maximal ideal, splitting the surjection and applying Nakayama to its kernel.

Localize $P^+$ at any one of the points of (4). Lift a basis modulo $s$. It generates by Nakayama. Every relation has coefficients divisible by $s$, and dividing by $s$ gives another relation, since $P^+$ has no $s$-torsion. The finitely generated relation module therefore equals $s$ times itself and vanishes by Nakayama. We have proved local freeness **before specialization**, including in the presence of arbitrary nilpotent layers in the original source. No completion or normality of the entire orbit closure enters this step.

## Y7. Comparing the actual representations

On the special orbit $P^+/sP^+$ is already killed by the reduced bound ideal, so its whole top class is its fibre. At $x$ this fibre is the direct sum over the one or two points in (4), by the two distinct roots. Denote one such point by $i$ and its stabilizer in $R$ by $R_i$. Pull the locally free module of Y6 along the corresponding path of Y4 to $\mathbf C[s]_{(s)}$. The pullback is free, with its special fibre the indicated summand. The path is fixed by $R_i$. This follows from the chain formulas, since the ordinary paths act on chain variables only and the paired path is invariant under the reciprocal scalings of the two isotropic lines. Interchanging those lines interchanges the paths. All these assertions also hold on the lifted divided coordinates by the identity on $s\ne0$.

At $s=1$ let $x_i(1)=\operatorname{Ad}(k_i)(a+y_i)$. The subgroup $k_i^{-1} R_i k_i$ is in $H_{y_i}$, by uniqueness of the semisimple and nilpotent parts. As in [R3](stabilizer.md#r3-a-constant-representation-along-each-flag), the formula
$$
 x_i(z^2)=z^2\operatorname{Ad}(\lambda(z))x_i(1)
$$
follows from the degrees of the chain and correction terms. The cocharacter acts by $z^{j-1-2h}$ on degree $h$ of a length-$j$ chain and commutes with $R$. It can be lifted over a further square root on the cover. Thus over an extension of $\mathbf C(s)$ the generic fibre of the pullback is the fibre of $P^\times$ at the displayed point, identified by C5 with $N_{s y_i}^{\rm fib}$. Multiplication in degree $j$ by $s^{-j}$ identifies $N_{y_i}^{\rm fib}$ with this space. The action of $R_i$ is the pullback through $h_i(r)=k_i^{-1} r k_i$. This calculation includes the compact action of the **linear** factor. The character of the generic fibre is constant. Each trace in the free module over the local parameter ring has this same value at zero. Character orthogonality on the compact form of $R_i$ now gives equality of classes.

Sum over the points, with their permutation by $R$. In the two-root case the reflection in Y4 gives one orbit with index two, so this is precisely finite-index induction from $R_i$. In the ordinary case there is just restriction along $h_i$. Use the retraction of [R2](stabilizer.md#r2-why-the-diagonal-subgroup-suffices) to recover the $K_x$-class. Finally sum over the layers by S2 and identify the result with the normalized induction by C7 and S1. In formulas, for the new finite set $\mathcal B_x$ of roots, taking an empty sum when excluded,
$$
 C_x^K(I)=\pi_x^*\sum_{i\in R\backslash\mathcal B_x}
      \operatorname{Ind}_{R_i}^R h_i^* C_{y_i}^H(X_{\rm src}).
 \tag{5}
$$
In particular the weak rank is $(1+e)$ times the source rank in the inverse diagram of Y4, or zero if excluded. If the source is supported on the boundary of its bound, these source fibres are zero. This proves the full formula on all finite-length bounded sources and all allowed Levi extensions. In the range $\kappa\ge c'_2$ use $q=0,1$ as in [I5](insertion.md#i5-lengths-and-checks) to obtain precisely (9.38).

**The fixed-flag inclusion before a cutoff.** For [#284](https://github.com/jiajunma/unipotentrepn/issues/284) one can also use Y1 alone with [the attainment part of I2](insertion.md#i2-complex-bounds-and-attainment). Decompose the **actual** source symbol support into its finitely many signed orbits by D1. The special closure of the union in C7 is the union of their special closures by finiteness. Apply (1) to each orbit with its own columns. Every point obtained lies below the insertion for that full shape, hence in its full orbit closure. For a representative $y$ in the given source support, I2 constructs the entire top shape up to full conjugation in $(0,y)+\mathfrak n$ at the fixed flag. Indeed send the constructed plane to the prescribed one by a Witt basis and conjugate the middle point by the full middle group. Any allowed identification of the middle carrying skew matrices to skew matrices preserves the Jordan lengths, so gives the same full middle orbit. The linear-factor symbol is zero by C2. Taking closures gives exactly [SupportInclusion](../../../CombUnipotent/LeviExtension/InducedBound.lean) with the original joint symbol support, also after full saturation if required. No common largest source shape is assumed.

## Y8. Small checks and implementation order

* At $q=0$, $e=1$, zero middle space and $\kappa=1$, the pivot has size zero. In a basis with $B=1$ and the two grading signs opposite, $A_+=X+s$, $J=1$ and $X$ is alternating. The two new values of $u$ are $i,-i$. The reflection swapping them gives the two-dimensional permutation representation for trivial data.
* At $q=1$ in the symplectic exception with middle columns $(2)$ and $\kappa=1$, the output columns are $(2,2)$, with zero third column. At the top $r_2=0$. The restriction of $BX$ to the two generators is the primitive symmetric form. A scalar primitive grading forces the chart empty. The split case gives two contributions of the same residual rank.
* At $q=2$ with orthogonal middle columns $(4,4)$ and $\kappa=1$, the new columns are $(4,4,2)$. There are two length-three chains. Their primitive plane is now the one on which to impose the split test. The old two-chains must have equal sign counts. The two shortened exceptional chains return one sign each.
* At $e=0$ the same proof uses only the rank equations, the one ordinary path and $P^+=P$. In particular tying a new column to several equal old columns introduces no choice of an ordering among them.

For [#415](https://github.com/jiajunma/unipotentrepn/issues/415) start with rank $r$ as a block-size parameter. Prove `BMSZ.Orbit.Eigenflag.opposite_schur` on matrices with the two unit minors. Use the equation over the reduced dense open only to deduce the polynomial identities of (2). Then prove `divided_minor_chart` and the finite module calculation of Y6, which use no representation theory. The remaining input for `BMSZ.Theory.LeviExtension.direct_fibre_class` is the explicit equivariance of the paths and C7. In this route the geometric proofs of [G2–G7](eigenflags.md) and the tangent calculation in [I3](insertion.md#i3-one-power-forces-all-flags-and-kills-their-vertical-tangent) can be checked independently.
