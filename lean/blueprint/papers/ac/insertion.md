# Parabolic induction at an arbitrary column

[AC companion](README.md) · [#377](https://github.com/jiajunma/unipotentrepn/issues/377) · [JAMS (9.33)–(9.38)](https://doi.org/10.1090/jams/1082) · [Counting v4 §§2.4, 2.6, 9.2](../../../../papers/BMSZ_counting_reduction_v4.pdf)

This gives a shorter option for the flag calculation in [G3–G6](eigenflags.md#g3-the-corrected-complex-table) and also removes the hypothesis $\kappa\ge c'_2$. One maximal rank forces the flag into a space of dimension $\kappa$ or $\kappa+1$. In the second case a single symmetric plane controls both the flag and its tangent. This allows one to use the same proof for all the linear blocks in induction by stages.

## I1. The insertion rule

Use the actual compact picture and Levi extension of [C1–C7](compact.md), with **any** positive isotropic dimension $\kappa$, even in quaternionic type. The complex isometry group is full. Use the columns $c'_j$, dimensions $r'_j$ and bottom signs $A'_d$ of the source as in [G1](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces) and [D1](signed.md#d1-the-sign-convention). Define
$$
 q=\#\{j\ge1:c'_j>\kappa\},\qquad b=\kappa-c'_{q+1},\qquad
 e=\begin{cases}
 1&\epsilon=(-1)^q\text{ and } b\text{ odd},\\
 0&\text{otherwise}.
 \end{cases}
$$
The new columns are
$$
 (c'_1,\ldots,c'_q,\ \kappa+e,\ \kappa-e,\ c'_{q+1},c'_{q+2},\ldots).
 \tag{I}
$$
Only actual positive lengths carry signs. Choose a nonnegative pair $W$ of sum $b-e$ and put $P=(e,e)$. The outputs have
$$
 \begin{aligned}
 A_d&=A'_d &&(1\le d<q),\\
 A_q&=A'_q-W-P &&(q>0),\\
 A_{q+1}&=P,\quad A_{q+2}=W,\\
 A_{d+2}&=A'_d &&(d>q,\ d\ge1).
 \end{aligned}
 \tag{I'}
$$
Keep exactly the nonnegative outputs obeying D1. Each has coefficient $1+e$ times the source coefficient. The new signature adds $(\kappa,\kappa)$. For a sum of classes extend this rule linearly. In the full stabilizer group use [formula (R)](stabilizer.md#r1-input-and-output) with the flags and paths below.

If $e=1$ the two new heights are still in order, since $c'_q\ge\kappa+1$ when $q>0$ and $b\ge1$. For $q>0$ the old rows of length $q$ are divided into $c'_q-\kappa-e$ rows of length $q$, $2e$ of length $q+1$ and $b-e$ of length $q+2$. All other old rows retain their parity. The rows of length $q$ and $q+2$ are subject to the even multiplicity rule exactly when $\epsilon=(-1)^q$. This proves the complex parity check, also for $q=0$ on ignoring the nonexistent row. In quaternionic type $b$ is even. For a valid source there is at least one admissible choice of $W$. In the paired case split the available equal counts equally, reserving $(1,1)$ when $e=1$ and $q>0$. There are enough pairs since $c'_q-\kappa\ge1$ in that case. In the free case take any split inside $A'_q$ of the required sum, working in units of two for the even-coordinate rule. At $q=0$ there is no availability constraint. The two new boxes on each extended chain have opposite signs. The exceptional pair in length $q+1$ has opposite bottom signs and replaces a split pair in length $q$ if $q>0$. This accounts for the signature, including a new split pair of one-chains at $q=0$.

## I2. Complex bounds and attainment

Work at $s=0$ in [the incidence (G2)](eigenflags.md#g2-the-family-before-any-rank-cutoff) with $Y=\overline{\mathcal O'}$. Write $\pi:E^\perp\to E^\perp/E$ and $\bar x$ for the middle transformation. For $j\ge0$,
$$
 r_j\le r'_j+2\kappa,\qquad
 r_{j+1}\le r'_j+\kappa,\qquad r_{j+2}\le r'_j .
$$
In fact $x^j E^\perp$ projects to $\operatorname{im}\bar x^j$ with kernel of dimension at most $\kappa$. Enlarging the domain to $V$ adds at most $\kappa$. For the second inequality use $xV\subset E^\perp$, and for the third also $xE=0$. These arguments allow the actual middle ranks on the right. Use the first inequalities through index $q$, the second at $q+1$ and the third from $q+2$ onwards. In exception $e=1$ the form $B(-,x^{q+1}-)$ is alternating, so $r_{q+1}$ is even. Its proposed upper bound $r'_q+\kappa$ is odd. Indeed $r'_q-c'_{q+1}=r'_{q+1}$ is even by the same form on the source. Lower this bound by one. The resulting bounds are exactly the ranks of (I), by summing its columns.

Build $x$ with those columns by G1. Include in $E$ the bottoms of **all** chains of length $\ge q+2$. When $e=1$ add one isotropic line in the bottom of the pair of length $q+1$, for its symmetric primitive form $\beta_{q+1}$. This is a totally isotropic $\kappa$-plane. In $E^\perp/E$ each fully selected block loses two positions. In the exceptional pair choose primitive isotropic generators $u,v$ in duality, the first selected. Quotienting loses the bottom on $u$ and perpendicularity loses the top on $v$. Thus this pair gives two lengths $q$, empty for $q=0$. The remaining chains are unchanged. This gives exactly the source partition.

As in G4, transitivity on flags and the action of the full middle group show that these equalities are attained for every flag and every prescribed middle point in $\mathcal O'$. The lifts form an affine space of upper blocks, on which attaining the finitely many ranks is a nonempty open condition. Taking closure, first on this space and then over the middle orbit, proves that the image is the closure of the shape (I). Over any top point the first and third inequalities together force equality of the middle ranks for **all** $j$. This excludes the entire boundary of the source.

## I3. One power forces all flags and kills their vertical tangent

Fix a top $x$. The following proof works over $\mathbf C$ and over $\mathbf C[h]/(h^2)$ for a first-order flag with the matrix fixed at $x$ and the parameter fixed at zero. In the second case the middle power $\bar x^q$ has split image of rank $r'_q$. Its upper minors vanish by the middle incidence condition, and a unit minor exists by I2 on reduction. The identical argument works for any local Artin complex algebra with the same reduction.

Let $F$ be the inverse image of $\operatorname{im}\bar x^q$ in $E^\perp$. It is free of rank $r'_q+\kappa$ and contains $x^qE^\perp$. Split $V=E^\perp\oplus H_1$ over the local ring. Consider the map
$$
 F\oplus H_1\longrightarrow V,\qquad (v,u)\longmapsto v+x^q u .
$$
Its source has rank $r'_q+2\kappa=r_q$. On reduction its image contains $x^q V$ of this dimension. Hence it has a left inverse by a unit minor. The map $x^q$ factors through it. The factor onto $F\oplus H_1$ is surjective on reduction, hence surjective, again by a unit minor. Its component into $H_1$ is just the projection along $E^\perp$. Consequently
$$
 E\subseteq F=x^qE^\perp,\qquad E\subseteq D_{q+1}=\ker x\cap x^q V.
 \tag{I3}
$$
All bottom spaces here are constant, by the original chain basis.

On $D_{q+1}$ use the pairing $\gamma(a,b)=B(u,b)$ where $x^q u=a$. It is well defined since $\ker x^q$ is perpendicular to $x^qV$. Formula (G1) identifies the radical with $D_{q+2}$ and the quotient pairing with $\beta_{q+1}$. The first inclusion of (I3) makes $E$ isotropic for $\gamma$, since the lifts can be chosen in $E^\perp$. This includes $q=0$.

* For $e=0$, $D_{q+1}$ has rank $\kappa$. The plane is that entire space by reduction and a unit minor.
* For $e=1$, $D_{q+1}$ has rank $\kappa+1$ and the radical has rank $\kappa-1$. Pick in $E$ a vector projecting to a primitive vector of the symmetric plane. Such a vector exists by reduction. Its projected line is isotropic and equals its perpendicular in that plane. Thus $E$ is contained in the inverse image of the line and equals it by equality of ranks on reduction. In hyperbolic coordinates a primitive isotropic vector satisfies $2uv=0$ with one coordinate a unit. The other is zero, even over the local ring. So there are precisely the two constant possibilities in I2.

These arguments prove both the classification and zero vertical tangent at once. They give the stronger inclusion $D_{q+2}\subseteq E$. For a varying matrix at $s=0$ the same upper minors as in I2 hold identically because the central incidence is reduced in the charts of G2. The lifting of chains and the Cayley chart in [G6](eigenflags.md#g6-the-parameter-has-order-one-on-each-branch) now give the tangent directions $[\mathfrak g,x]$, and $x+s a_i$ adds the parameter direction. Thus [G5–G7](eigenflags.md#g5-elementary-local-algebra-for-the-projection) give one formal graph over $(w,s)$ per flag, separated after inverting $s$. Only the vertical tangent argument of G6 needed replacement.

## I4. A single exceptional deformation

Ordinary chains of length $\ge q+2$ use [D3](signed.md#d3-deformations-inside-the-cartan-slice). They give both limiting eigenspaces at the bottom and preserve bottom signs on shortening by two. Leave chains of length $\le q$ unchanged. If $e=1$, put $n=q+1$. On the exceptional pair choose $\beta_n$-isotropic generators $u,v$ paired to $1$. Use the two free modules over $\mathbf C[s]$
$$
 \mathbf C[s,T]u/(T^q(T-s)u),\qquad
 \mathbf C[s,T]v/(T^q(T+s)v).
$$
Write $X_s$ for multiplication by $T$ in the fixed bases of degrees $0,\ldots,q$. Set each summand isotropic and define the cross pairing by
$$
 B_s(fu,gv)=[T^q]\big(f(-T)g(T)\bmod T^q(T+s)\big)
$$
with reverse pairing determined by symmetry $\epsilon$. Substitution $T\mapsto -T$ takes the first relation into the second up to sign, so this is well defined and $X_s$ is skew. On reduction the reverse pairing agrees with (G1) since $\epsilon=(-1)^q$. The anti-diagonal is unchanged and entries before it vanish. For clarity, for $i+j\ge q$ the entry in order $T^iu,T^jv$ is $(-1)^i(-s)^{i+j-q}$, and in order $T^iv,T^ju$ it is $(-1)^i s^{i+j-q}$.

Write $B_s=B(C_s-,-)$. The operator $C_s-1$ strictly lowers the chain index and preserves the two individual chains. A term lowering it by $l>0$ is proportional to $s^l$. Conjugation by $C_s^{1/2}$, a finite binomial sum, carries $X_s$ to a skew operator for the original form. The $s,-s$ eigenspaces limit to the bottoms on $u,v$ respectively. Before transfer these lines are already $T^qu,T^qv$. Thus the involution of [D2](signed.md#d2-which-complex-graphs-can-contribute) replaces the chosen line by $L$ of the other line. The exception can occur only in ordinary real or metaplectic types. There $\eta=\epsilon=(-1)^q$, so $S_n$ is an orthogonal involution on this plane. Both flags survive if it exchanges the isotropic lines, equivalently its signs are $(1,1)$. Neither survives for a scalar involution.

In the split case $S_nu=a v$ and $S_nv=a^{-1}u$ for a nonzero $a$. On degree $i$ include the factor $(-1)^{q-i}$. This operator anticommutes with $X_s$ including its last step. The two entries just displayed show directly that the multiplier on $B_s$ is $(-1)^q=\eta$. Hence $L=\alpha S$ is an isometry and commutes with $C_s$ and its square root. The transferred path lies in $\mathfrak p$. For $q>0$ the zero-primary chains have generators $(T-s)u,(T+s)v$ and length $q$. Their bottoms are exchanged up to scalars, hence give a split pair. For $q=0$ there is no such chain. Swapping the two isotropic lines gives the other flag with the same residual signs. This proves exactly the subtraction of $P$ in (I') and deals with excluded target signs too.

## I5. Lengths and checks

For a reduced source layer the completed lattice in [D4](signed.md#d4-why-a-surviving-graph-contributes-its-source-length-once) is free over $\mathbf C[[w_+,s]]$. All its inputs were proved unchanged in I2–I4. In particular the fixed locus away from $s=0$ after $w_+=0$ is a product of one copy of $\mathbf C((s))$ per surviving flag. The correction by a Cayley element through $1$ sets $w_+=0$ on each path without changing any generic signed label. Thus each stable graph contributes the original layer rank once. The source is recovered from the output by (I'), so that the top coefficient is $1+e$ as claimed. Add over reduced layers by [S1–S4](specialization.md). This proves the rule on the actual normalized induction, and [PJ6](parabolic-core.md#pj6-the-entire-extension-in-proposition-95) gives its annihilator bound directly. Another proof of the latter applies [P1–P7](annihilator.md) to the specialized symbol.

For full classes the paths in I4 commute with the stabilizer of the selected line in the diagonal subgroup, since in the symmetric plane it scales $u,v$ reciprocally. Interchanging lines exchanges the two paths. The map $X_s$ has ordinary chain steps of weight $-2$ and last diagonal step of weight zero with coefficient $\pm s$. In $C_s$ the lowering term with coefficient proportional to $s^l$ has conjugation weight $2l$ under the cocharacter of [R2](stabilizer.md#r2-why-the-diagonal-subgroup-suffices). Thus the equality $x_i(z^2)=z^2\operatorname{Ad}(\lambda(z))x_i(1)$ holds also on this pair. The proof of [R3–R4](stabilizer.md#r3-a-constant-representation-along-each-flag) now gives (R) verbatim, with the source fibre carrying the compact linear action. No count of real flags enters either assertion.

**Comparison with 9.5.** The original range has $q=0$ or $1$. For $q=0$ one has $b=\delta$ and $W$ is the new two-row pair in [D5](signed.md#d5-the-complete-formula). For $q=1$ the pair $W$ is the new three-row pair and $A'_1-W-P$ is the remaining one-row pair of size $-\delta-e$. In the symplectic odd exception $e=1$, the last pair is $((-\delta-1)/2,(-\delta-1)/2)$. The pair to restore to the source is larger by $(1,1)$. These are exactly the six corrected rows.

**Further tests.**

* For $c'=(4,4,2,2)$ and $\kappa=2$ one has $q=2$, $b=0$. The new columns are $(4,4,2,2,2,2)$. No choice of which equal column to use appears. The two length-four chains become length six.
* For a symplectic source with five two-chains of signs $(3,2)$ and $\kappa=2$, $q=2$ and $b=2$. The length-four signs can be $(2,0),(1,1),(0,2)$ and the length-two signs are their complements in $(3,2)$. Each has coefficient one.
* For an orthogonal source with four two-chains and $\kappa=1$, $q=2$ and $e=1$. The output has a split pair each of lengths two and three. The two flags lie in the primitive plane of length three. The coefficient is two, even though the surviving signed output is unique.
* For a symplectic source with four three-chains and $\kappa=1$, $q=3$ and $e=1$. Replace the preceding lengths by three and four. The pure signs on the four-chains give the correct number of boxes but no stable flag. The split choice contributes twice.

For [#377](https://github.com/jiajunma/unipotentrepn/issues/377) the proposed targets are `BMSZ.Orbit.Eigenflag.insert_top_flags`, `insert_branches` and `BMSZ.Theory.LeviExtension.induced_insert_cycle`. For the shortest proof of [#337](https://github.com/jiajunma/unipotentrepn/issues/337) and [#338](https://github.com/jiajunma/unipotentrepn/issues/338) one can use the argument of I2–I4 just at $q=0,1$ and reuse D4 without a general insertion datatype.
