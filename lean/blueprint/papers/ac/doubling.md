# Computing both geometric lifts on a single fibre

[AC companion](README.md) · [#356](https://github.com/jiajunma/unipotentrepn/issues/356) · [#357](https://github.com/jiajunma/unipotentrepn/issues/357) · [JAMS 4.3–4.4 and 10.1–10.6](https://doi.org/10.1090/jams/1082) · [A02, A05, A06](../../../../papers/BMSZ_correction.tex#L25)

The central calculation is an identity of maps **out of the full group in (4.9)** on its matching central sector. It is enough to read one doubled orbit at a time. We allow a finite-dimensional algebraic representation of the entire stabilizer, including its unipotent radical. There is no simplicity, admissibility or one-dimensionality condition on the fibre. The analytic comparison with normalized sections will use this identity only after we have summed the prescribed members.

## T1. A point of the joint space

For a first lift from $s'$ to $s$, write $V,W$ for the source and target defining spaces. Use the bilinear adjoint $B_W(u,f^*v)=B_V(fu,v)$. For $f:W\to V$ put
$$
 x=f^*f,\qquad y=ff^*,\qquad fS_W=-S_V f .
$$
The last equality defines the corrected polarization. Indeed $fL_W=i\eta_W L_Vf$, $\eta_V=-\eta_W$ and $i\eta_W\alpha_V/\alpha_W=-1$ in [D1](signed.md#d1-the-sign-convention). The adjoint **preserves** the normalized sign, by the opposite multipliers of the two forms. Thus both products reverse sign. They are skew for the corresponding bilinear forms, since $(f^*)^*=-f$. The target moment is $x$, although the arrow $f$ starts at the target.

Fix a nilpotent $x\in\mathfrak p_W$. On $U_x=W/\ker x$ put
$$
 B_x([u],[v])=B_W(u,xv),\qquad S_x[u]=[-S_W u].
$$
The form has radical zero, symmetry $-\epsilon_W$ and grading multiplier $-\eta_W$. The map induced by $x$ is skew and reverses the grading. For every $f$ with first moment $x$ and nondegenerate image, $\ker f=\ker x$ and $f$ factors through a graded isometry of $U_x$ onto its image. Conversely any graded isometric embedding $j:U_x\to V$ gives $f=j\circ\mathrm{quot}$ with $f^*f=x$. The second moment on $jU_x$ is the induced $x$ because $yf=fx$. On $D=(jU_x)^\perp$ it vanishes.

Allow initially an arbitrary $f$ over $x$. The radical of its image is graded. Choose a graded linear complement in the image and project to it along the radical. The form pulled back to $W$ is unchanged. This produces a nondegenerate representative, also without a grading for the complex moment maps. All graded embeddings differ by an isometry of $V$ preserving the grading. In fact the complements have the same two dimensions and the same symmetry and multiplier. Match bases on the two summands when the multiplier is positive and dual bases when it is negative, as in D1. This proves the transitivity in Lemma 4.3. Forgetting the grading, existence is equivalent to $\dim V\ge\operatorname{rank} x$. If the complement must be alternating its dimension is automatically even, by the same assertion for $V,U_x$. This gives the existence test of Lemma 4.4.

Use $K_W,K_V$ for the **complex** compact groups including the indicated covers. Every $k\in (K_W)_x$ acts isometrically on $U_x$. Transport this action to $jU_x$, extend by the identity on $D$ and lift to $K_V$. We have proved the exact sequence
$$
 1\longrightarrow H_f\longrightarrow
 (K_W\times K_V)_f\longrightarrow (K_W)_x\longrightarrow1 .
$$
The group $H_f$ is the preimage of the graded isometry group of $D$ acting trivially on $jU_x$. It includes the entire source deck group. On a bundle with fibre $F_y$ the lifted fibre is
$$
  \big(F_y\otimes\zeta_{s,s'}\big)_{H_f}.
  \tag{T1}
$$
The joint stabilizer acts on $F_y$ by its source projection. The result is independent of the lift of $k$ by the quotient relation. It is algebraic. On the matrix groups, the chosen extension of the action on $U_x$ is algebraic in $k$. On the square-root cover the two lifts differ by the deck involution. A coefficient invariant under that change is regular downstairs by writing it in the basis $1,z$ where $z^2=\det$. Exactness follows by compact averaging, since $H_f$ is a product of classical graded isometry groups up to the finite central cover. These claims also follow from the actual [bundle comparison](../AC.md#ac16-evaluation-and-the-stabilizer-quotient). In particular T1 defines an additive map on the complex Grothendieck group and preserves the cone of actual classes.

## T2. The bottom rule and the two possible kernels

Write $F=(F_1,F_2,\ldots)$ for the sign pairs at the bottoms of the chains of $x$ in D1. Write $\operatorname{tail}F=(F_2,F_3,\ldots)$ and $\sigma(F)$ for the sum of signs over **all boxes**, alternating along each chain. A pair $e$ added to a sequence below is added at length one only. Passing to $U_x$ deletes the bottom of each chain. Its new bottom originally had the opposite sign. The minus in $S_x$ restores precisely the old bottom sign. Thus the sequence of $y$ is
$$
 A=\operatorname{tail}F+e,\qquad
 e=\sigma(s')-\sigma(\operatorname{tail}F).
 \tag{T2}
$$
Here $\sigma(s')$ denotes the two dimensions of the chosen signature. Both coordinates must be nonnegative and must be the sign pair of a nondegenerate graded complement. The multiplicity tests of D1 are sufficient by T1. In particular for the full complex group the columns of the descent are $(c_2+d,c_3,c_4,\ldots)$ where $d=\dim V-\operatorname{rank}x$. This proves the shape assertion of Lemma 4.4. In the good range there are just two cases.

* If $d=0$, $f$ is onto and $H_f$ is the deck group, trivial in the linear case. The fibre has its full dimension when the deck character of the source times the vacuum is trivial. The opposite sector dies.
* If $d=1$, the complement is an orthogonal line in type $B$ or $D$. The kernel is generated by the reflection $h$ in this line. Its determinant on $V$ is $-1$. The two projections $(1\pm h)/2$ split the **twisted** fibre, with the plus space computing coinvariants. A determinant twist interchanges the two spaces. The two quotient dimensions add to $\dim F_y$, whatever the action on $F_y$. This needs no semisimplicity of the whole stabilizer.

For these two values of $d$ every point over $x$ is already nondegenerate. For $d=0$ this follows from $\operatorname{rank} f\ge\operatorname{rank} x$. For $d=1$ surjectivity would give $\operatorname{rank}x=\dim V$, since $f^*$ would be injective. Thus $\operatorname{rank} f=\operatorname{rank} x$ and the image has zero radical. T1 applies for larger $d$ to the nondegenerate orbit. It will be important for regular descent that larger $d$ can occur in §8.

A source of type $M=\widetilde C$ must be genuine for the full-rank alternative. An output of type $M$ is genuine when nonzero, by the target vacuum. For two successive steps the restrictions of the two vacua to the intermediate group multiply to $1$. On $B,D,C^*$ both are trivial. On $C,M,D^*$ the first is the power $-(p'-q')/2$ of $\det_i$ and the second is the power $(p''-q'')/2$. Here $p''=p'+\kappa$, $q''=q'+\kappa$. In the metaplectic case take integer powers of the **same** square root, including its value on the deck group. See [the corrected characters](../../../CombUnipotent/AC/CompactVacua.lean). This explains the use of the dual cover in [the second kernel](../../../CombUnipotent/Homogeneous/KernelVacuum.lean).

## T3. Dimensions and the second descent

Fix the intermediate orbit $\mathcal O$ in Definition 10.1 and put
$$
 N=\dim W,\quad n=\dim V,\quad p=c_1(\mathcal O),\quad q=c_2(\mathcal O),
 \quad a=p-q,\quad d=n-(N-p).
$$
Here $p,q$ are column lengths. The symbols $p',q'$ and $p'',q''$ retain their signature meanings. Missing columns are zero. First assume $N\ge2$. Regularity means $d=0$ or $d>0$ with $p=q$. Goodness additionally requires $a>0$ for $B,D$, $d\le1$ for $C,M$ and $d=0$ for the quaternionic types. Hence $d=0$ for $B,D$. The source orbit $\mathcal O'$ has first column $u=q+d$. Set $\delta=\kappa-u$ as in §9.6. The doubled target $s''$ has the source type and dimensions $(p'+\kappa,q'+\kappa)$. Its complex orbit $\mathcal O''$ is induced from $\mathcal O'$.

| Intermediate type | $d$ | $\kappa$ | $\delta$ | First three doubled columns | Second excess |
|---|---:|---:|---:|---|---:|
| $B,D$ | $0$ | $p-1$ | $a-1$ | $(p-1,p-1,q)$ | $1$ |
| $C,M$ | $0$ | $p+1$ | $a+1$ | $(p+2,p,q)$ | $0$ |
| $C,M$ | $1$ | $p$ | $-1$ | $(p+1,p,p)$ | $0$ |
| $D^*,C^*$ | $0$ | $p$ | $a$ | $(p,p,q)$ | $0$ |

The later columns are $c_3(\mathcal O),c_4(\mathcal O),\ldots$. To derive the table, substitute $n=N-p+d$ into the three formulas of Definition 10.1. In the first row $p\ge2$ since $p>q$ and $N\ge2$. In all rows $\kappa>0$ and $\kappa\ge c_3(\mathcal O)=c_2(\mathcal O')$. In $C,M$, $a$ is even because one-chains pair. In quaternionic type all chain multiplicities and thus $p,q,\kappa$ are even whenever a signed intermediate orbit exists. Even without such an orbit, the signature dimensions $N,n$ imply even $\kappa=p=N-n$. The [complex table G3](eigenflags.md#g3-the-corrected-complex-table) at the **source** type now gives the displayed columns. In particular for intermediate $C^*$ the doubled type is orthogonal $D^*$, and $a$ is even by the symplectic parity of the intermediate shape. For intermediate $D^*$ the doubled type is symplectic $C^*$, so the complex column rule needs no parity on $a$.

The last column is $N-(n+2\kappa-c_1(\mathcal O''))$. In the first row the two leading columns are equal, allowing excess one. In the next two the first column is strictly larger than the second, as required in doubled type $B,D$. The last row has excess zero. Deleting the first column and adding the stated excess to the new first column recovers $\mathcal O$ throughout. This proves [Lemma 10.3](../../../CombUnipotent/Orbit/Doubling.lean) also for trailing zeros.

## T4. Every route from a source orbit to a doubled orbit

Let $A$ be the signed source of shape $\mathcal O'$. If no such orbit exists, the source group is zero. Write $F$ for the intermediate signed shape of $\mathcal O$ and $Z$ for the doubled signed shape of $\mathcal O''$. Let $0$ in a pair slot mean $(0,0)$, put $b_t=(t,t)$ and use $e_+=(1,0),e_-=(0,1)$. Concatenation is denoted by commas. For example $(P,Q,A)$ starts with the two pairs $P,Q$ and continues with all of $A$. Write $A-e$ for subtraction at length one, possible only if $e\le A_1$.

The table lists every nonzero **candidate** over a fixed $A$. The last column is the total rank at that $Z$ for a fibre of dimension $m$ in the matching sector. In the $C,M$ rows this includes both the given fibre and its determinant translate. In $B,D$ and $C^*$ the sum ranges over all allowed intermediate signatures of size $N$.

| Intermediate | Conditions | $Z$ | $F$ giving this $Z$ | Total |
|---|---|---|---|---:|
| $B,D$ | $Q=(v,w)$, $v+w=a-1$ | $(0,Q,A)$ | $(Q+e_+,A)$ and $(Q+e_-,A)$ | $2m$ |
| $C,M$ | $d=0$ | $(b_1,b_{a/2},A)$ | $(b_{a/2},A)$ | $2m$ |
| $C,M$ | $d=1$, $e=e_\pm\le A_1$ | $(e,0,A-e)$ | $(0,A-e)$ | $m$ |
| $D^*$ | $d=0$ | $(0,b_{a/2},A)$ | $(b_{a/2},A)$ | $m$ |
| $C^*$ | $Q=(v,w)$, $v+w=a$, both even | $(0,Q,A)$ | $(Q,A)$ | $m$ |

All free coordinates are nonnegative integers. Each row records the coefficient **per choice** of $Q$ or $e$. Verify it as follows.

1. For $B,D$, T2 gives $A=\operatorname{tail}F$ and $F=\operatorname{tail}Z+e$ since the second excess is one. T3 gives $Z_1=0$, and $Z_2$ is unrestricted with total $a-1$. Thus the two options for $F$ differ in their total signatures. Both occur in (7.19). The second reflection preserves the whole first fibre by T5 below. Hence both contribute $m$.
2. For $C,M$ with $d=0$, both steps are onto. The intermediate one-pair has to be $b_{a/2}$ by D1. Write $Z=(P,b_{a/2},A)$. The part from $A$ adds $(q,q)$ to $\sigma(A)$ because each of its $q$ chains gains two boxes. The two-chains from $b_{a/2}$ add $(a,a)$. The prescribed increase $(p+1,p+1)$ forces $P=b_1$. Each of the two inputs has rank $m$. If the two representations happen to be isomorphic the sum still has two terms.
3. For $C,M$ with $d=1$, $a=0$ forces $F_1=0$. The first step supplies $e$ to $A$ and the second step supplies no excess. The two-box increase on the remaining $q=p$ chains leaves exactly $e$ to be restored at $Z_1$. Thus $Z=(e,0,A-e)$. The first reflection splits the two input ranks as in T2 and the second step preserves these ranks. For a fixed $Z$ only its displayed $e$ is possible. In particular choosing one of several indistinguishable one-chains produces no extra factor.
4. In the quaternionic types both steps are onto and $Z_1=0$. The only choice is $F_1=Z_2$. For $D^*$ the counts are equal, and for $C^*$ both are even. Here $q$ is even because the source is signed and quaternionic, so $a=p-q$ is even. In $C^*$ the allowed $F_1$ specify the intermediate signatures, while $D^*$ has just the balanced signature. Each displayed doubled orbit receives one copy of rank $m$.

In each row the remaining pairs have the required parity by D1, since moving one length changes the type to its dual. The sum over all boxes of $F$ has the intermediate signature condition by that same table. For $Z$ each chain of $A$ moved by two adds $(1,1)$, each new two-chain adds $(1,1)$ and the one-chains have been accounted for explicitly. Hence $\sigma(Z)=\sigma(A)+(\kappa,\kappa)$. Conversely every entry gives an embedding at both steps by T1 and T2. The first two columns of T3 and T2 exclude all other entries, so the rank is zero there. In particular these arguments also handle a type with no signed orbit over a specified complex bound.

## T5. The second kernel and detection

Write $g:W''\to W$ for a joint point of the second step, with $gg^*=x=f^*f$ by conjugating the intermediate representative. The matrices underlying elements of $H_g$ fix $\operatorname{im}g$ pointwise. If $g$ is onto they are the identity. Otherwise $f$ is onto by T3, and
$$
 \operatorname{im} f^*=\operatorname{im}(f^*f)
                  =\operatorname{im}(gg^*)\subseteq \operatorname{im}g .
$$
For every such matrix $h$, pairing $hu$ with $f^*v$ gives $fh=f$. Thus any element of $H_g$ admits the **identity** on $V$ as partner in the first joint stabilizer, including its choice of sheet. Its only action on T1 is the first target vacuum. Multiplying by the second source vacuum cancels it by T2. There are no further relations on this fibre. This proves the rank assertions in T4.

For [Lemma 10.4](../../../CombUnipotent/Homogeneous/Lemma104.lean), let $P$ be the first prediction for an actual source class and $0\preceq E\preceq P$. For each orbit $F$ with positive rank in $P$, T4 supplies a $Z$ above it. In the $B,D$ case remove one unit from any positive coordinate of $F_1$ to form $Q$. This is possible because $a>0$. In the excess-one first step use the actual complement $e$ specified by $\sigma(s')$. For every **fixed** intermediate signature, T2 gives a unique $F$ over that $Z$.

Let $L$ denote the second lifting map. For an effective class $Y$, $\operatorname{rk}_Z LY\le\operatorname{rk}_F Y$ by the quotient in T1. There is equality on $P$ by the kernel calculation. Apply the inequality to $E$ and $P-E$ and add. Equality follows for $E$. Any nonzero effective $E$ has a positive rank at some $F$, since it is represented by actual finite-dimensional fibres and every zero-dimensional space is zero. Hence $LE\ne0$. This proof works in the complexified group using only the effective cone of (4.9), even if the inequalities have been obtained from different filtrations.

## T6. From the table to Proposition 10.5

For each prescribed member $i$, let $D_i$ denote the first lifting map, $L_i$ the second and $A_i$ the input class. Use a common $A_0$ except for the second $C,M$ member, which uses $A_0\otimes\det$. Let $r$ be $2$ for $B,D$ and $1$ otherwise. On the matching sector we have
$$
 \sum_i \operatorname{wk}\big(L_i D_i A_i\big)
   = r\,\operatorname{Ind}^{s''}_{s'}\big(\operatorname{wk} A_0\big).
 \tag{T6}
$$
The map on the right is the signed orbit map. Indeed apply [D5](signed.md#d5-the-complete-formula) in the **doubled type**, in the order of T4.

* $M,C$ with $\delta=a-1\ge0$ allows every $Q$ of that size once. The multiplier $r=2$ gives the two contributions.
* $D,B$ with $\delta=a+1$ positive odd gives a split pair of ones and multiplicity two.
* $D,B$ with $\delta=-1$ moves exactly one available signed unit and has coefficient one for each sign.
* $C^*$ with $\delta=a\ge0$ even gives the equal pair once.
* $D^*$ with $\delta=a\ge0$ even gives each even split once.

These are precisely T4. Exactness of T1 makes each output rank additive under short exact sequences. Linear extension proves T6 on the whole matching sector without selecting a basis of irreducibles. On the other central sector the geometric side vanishes by T2. No assertion equating that zero with the induction of a nonmatching class is needed.

Now take $A_0=\operatorname{AC}_{\mathcal O'}(\pi')$ with the extension to the Levi and the genuineness required by Proposition 10.5. A linear character twist keeps a good filtration, changes Lie operators only by scalars and tensors all stabilizer fibres with its restriction. Thus the first inputs in T6 are exactly those of the proposition. The numerical conditions of 9.5 hold by T3. Replace the induction on signed orbits by the weak cycle of the **normalized** smooth induction using [Proposition 9.5](signed.md#d5-the-complete-formula). This proves (a)–(d), for any extension allowed there. In particular the choice of the extra linear-factor action has no effect on this weak comparison.

The arguments are compatible with the [marked computation](../../../CombUnipotent/MYD/DoubleFormula.lean) and [the source assignment](../../../CombUnipotent/LeviExtension/SourceTerms.lean). T1–T6 give separate targets `BMSZ.Homogeneous.double_rank_at` and `BMSZ.Homogeneous.double_weak` in [#356](https://github.com/jiajunma/unipotentrepn/issues/356). They avoid a detour through characters of the admissible lines.

## T7. Sizes below the doubling range

Theorem 10.2 requires a separate computation for $N\le1$. Keep its good descent, boundedness and strict convergence hypothesis. Every classical Lie algebra is zero in the following table.

| Target type and size | Source type and size | Source selection | Target action |
|---|---|---|---|
| $B,1$ | $M,0$ | genuine part | trivial on the orthogonal line |
| $M,0$ | $B,1$ | trivial part on the orthogonal line | genuine sign |
| $C,0$ | $D,0$ | whole space | trivial |
| $C^*,0$ or $D^*,0$ | $D^*,0$ or $C^*,0$ respectively | whole space | trivial |

Indeed for $N=1$ only the orthogonal line has this size. Here $p=1,q=0$ forces $n=0$. At $N=0$ the condition $p>q$ excludes $D$ as well as $B$. The quaternionic source must have size zero. The ordinary symplectic types allow $n\in\{0,1\}$, and the parity of the Howe dual selects the indicated value. Either signature of the orthogonal line works.

The joint space is zero. The polynomial and smooth oscillator lines have the same character by T2. In the two rows involving $M$ the square-root coordinate on the zero space still has values $\pm1$ and its exponent is odd. All source groups are finite, and all admissible sources are finite dimensional by decomposition into the two eigenspaces at most. The algebraic and smooth quotients are the image of
$$
 P=\frac{1}{\#G_{s'}}\sum_{h\in G_{s'}}\zeta_{s,s'}(1,h)\,\pi'(h).
$$
Indeed each difference is killed and $1-P$ is the average of differences. The integral pairing is the original nondegenerate tensor pairing with this projector inserted, times the positive Haar mass. Its left radical is exactly $\ker P$. This also follows from [the compact splitting](../../../CombUnipotent/Howe/CompactSourceSplit.lean) and [kernel equality](../../../CombUnipotent/Howe/CompactSourceKernel.lean). On the geometric side $H_f=K_V$ at the unique joint point. T1 gives the same projection and target action. A finite filtration over the zero Lie algebra adds its successive vector-space classes to the original representation. The only possible orbit bound is $\{0\}$, so all three cycles are exactly the stated class. This gives the complete small-size proof for `BMSZ.AC.zero_joint_theorem_10_2` in [#357](https://github.com/jiajunma/unipotentrepn/issues/357).

## Tests distinguishing the coefficients

* For intermediate $D$ with shape $(1,1)$ and source of size zero, $\kappa=1$. Over each doubled two-chain there are two possible residual signs. The two intermediate orbits are in different signatures, even though the underlying complex orbit is always zero.
* For intermediate $C$ of size two with one two-chain, take $n=2$. Then $p=q=1$ and $d=1$. Take a source over zero with one sign of each kind. At either of the two possible doubled orbits the first quotient selects one reflection eigenspace. A trivial source and its determinant twist give contributions $1$ and $0$ respectively. Their sum is $1$. On a fibre carrying both characters their sum is $2$.
* With the same intermediate orbit and $n=1$ the type is $M$. Now $d=0$, $\delta=1$ and the new one-chains in the doubled target must be split. The two terms each contribute the full rank. Claiming either one alone accounts for the entire induced rank loses a factor of two.
* With no signed source over the chosen bound every coefficient is zero. The conclusion is identical for an actual class supported strictly below a nonempty bound. T6 also holds on virtual classes, while the conclusion of T5 concerning detection uses effectivity.
