# The cycle of the recursive construction

[AC companion](README.md) · [#368](https://github.com/jiajunma/unipotentrepn/issues/368) · [#361](https://github.com/jiajunma/unipotentrepn/issues/361) · [#19](https://github.com/jiajunma/unipotentrepn/issues/19) · [JAMS (3.16), (4.22), 5.1(b), 10.9 and 11](https://doi.org/10.1090/jams/1082) · [Corrected induction estimate](../../../../papers/BMSZ_estimates.tex)

**Result.** For every extended good-parity painting $\tau$ of one of the six types, let $\mathcal O$ be its dual shape in Definition 4.5. The following three representations are $\mathcal O$-bounded. Their full associated cycles coincide with (4.22), including on the prescribed covers.

1. The recursively defined full smooth representation (3.16).
2. The recursion taking the integral quotient at **every** step, with any of the normalized realizations below.
3. The full algebraic recursion beginning at the same seed.

The same cycle occurs for any intervening quotient through which these comparisons factor. The common cycle is nonzero and consists of one admissible line on each of a set of distinct signed orbits. In particular this proves Theorem 5.1(b) for the constructed representations independently of Part (a). No assertion of irreducibility, no transfer of infinitesimal characters, no comparison of primitive ideals, and no growth bound for the previous **full** lift will be needed. The point is to use [Theorem 10.2](equality.md) inductively on the **integral** representations.

## H1. The data passed to the next step

The precise domain is [`Paint`](../../../CombUnipotent/Analysis/IntegralTenPaint.lean) on the list of positive rows of $\check{\mathcal O}$, with its actual ordered signatures. In the ordinary types it consists of an extended painting with a subset of the primitive pairs. Both $B$ labels are allowed. In the two starred types use the respective extended painting sets of Counting v4, §10. The following finite data are sufficient to apply the proof.

* Use the [corrected descent](../../../CombUnipotent/MYD/DescentTotal.lean) on ordinary paintings, deleting the first dual row at each nonempty step. In the type $D$ correction check every letter in the interval $c_2(\iota)\le i\le c_1(\iota)$ for membership in $\{r,d\}$. In a selected pair use the corrected column lengths. Transport the selected pairs with the surviving positions. The [primitive-pair calculation](../../../CombUnipotent/MYD/Primitive.lean) shifts their indices on passing from $C,M$ and keeps them on passing from $B,D$. The [starred programs](../../../CombUnipotent/Analysis/IntegralTenStarProgram.lean) use their prescribed signature descent. Write $\tau'$ for the resulting painting. The types are dual under $B\leftrightarrow M$, $D\leftrightarrow C$ and $D^*\leftrightarrow C^*$.
* At a nonempty step the two twists are as follows. For $C,M$ twist the input by $\det^{\varepsilon_{\wp}}$, with $\varepsilon_{\wp}$ the first selection bit. For $B,D$ twist the output by the sign character whose restriction to the complex compact group is $\det_{-1}^{\varepsilon_\tau}$. In the starred types both twists are trivial. Every unspecified twist is trivial. See the [two maps](../../../CombUnipotent/Analysis/IntegralTenPainted.lean). A sign twist leaves the infinitesimal action and filtration unchanged and tensors every layer by its restriction. A pairing with the inverse twist keeps the coefficient bound.
* For the empty dual diagram, use the character of [M5](marks.md#m5-iteration-and-checks-on-the-signs). The exceptional formal descent of an empty $D$ or $D^*$ to the single row $[1]$ is for the parameter conventions. It creates no further lift here. Conversely a nonempty single row $[1]$ in $C$ or $C^*$ has target dimension zero and **does** take a step.

The proof uses the project's finite results on the domain, including the separate [ordinary and quaternionic cases of `paint_step`](../../../CombUnipotent/Homogeneous/PaintRecursion.lean). It also works for any list of signatures and twists satisfying the same size and goodness tests, with its own recursively calculated cycle. Nonvanishing for such an arbitrary list is not asserted.

## H2. Checking the shapes

For clarity write $R$ for the sum of the rows, $x=r_1>0$, $y=r_2$ (zero if absent). The $B,M$ rows are even and the other rows odd. In $C,C^*$ the number of rows is odd, in $D,D^*$ even. Let $\lambda_s$ be $1$ for $B$, $-1$ for $C,C^*$ and $0$ otherwise. Put
$$
 N=R+\lambda_s,\qquad n=R-x+\lambda_{s'} .
$$
These are the target and source dimensions. To compute the columns of $\mathcal O$ in $B,D,D^*$ put $x+1$ first and pair the remaining rows. In the other cases pair all rows from the start. A positive equal pair stays unchanged. A strict positive pair $(u,v)$ gives $(u-1,v+1)$. A remaining even row $u$ gives $(u-1,1)$ and a remaining odd row $u$ gives $(u-1)$, with zeros suppressed. Empty $B$ gives the column $(1)$ and the other valid empty cases give the empty shape.

These columns are decreasing in the weak sense. The gap in a strict pair is at least two, its second entry can only increase and the next first entry can only decrease. Equal parity of the entries of each column pair, with an implicit terminal zero, gives the required parity of the forbidden row multiplicities. The sums give the stated dimensions, including the singleton cases. This is the [finite diagram rule](../../../CombUnipotent/Orbit/BV.lean), independent of the associated variety of any maximal ideal.

Let $p,q$ be the first two columns, zero where absent. Compute $d=n-N+p$.

| Target case | Columns at the start | $d$ | Reason for goodness |
|---|---|---:|---|
| $B,D,D^*$ | $p=x+1,\ q\le y$ | $0$ | $p>q$ |
| $C,M$ with $x=y>0$ | $p=q=x$ | $1$ | no length-one chains |
| $C,M,C^*$ with $x>y>0$ | $p=x-1,\ q=y+1$ | $0$ | zero excess |
| $C,C^*$ with just $x$ | $p=x-1,\ q=0$ | $0$ | zero excess |
| $M$ with just $x$ | $p=x-1,\ q=1$ | $0$ | zero excess |

In $C^*$ a balanced first pair is excluded by the [quaternionic domain](../../../CombUnipotent/Analysis/IntegralTenStarProgram.lean) using the painting criterion of Counting 10.1, proved in this library. Deleting $p$ and replacing $q$ by $q+d$ gives the columns for $\tau'$ in each row. In the balanced case it changes $x$ to $x+1$, the unpaired first column after descent. For a lone even row the remaining $1$ gives the empty $B$ seed. This proves 4.7 and 10.10 in the range of the recursion. Compare [the ordinary statement](../../../CombUnipotent/Analysis/IntegralTenOrdinary.lean) and the [starred statement](../../../CombUnipotent/Analysis/IntegralTenStarProgram.lean). For the separate empty case in 4.7 delete the first column of the zero orbit and put in the dimension of the prescribed source as the excess. This gives the source zero orbit as well.

## H3. Multiplicity one by reconstruction

Write $P_\tau$ for the class computed by (4.22), with the input and output twists of H1. The explicit rule [M3–M5](marks.md#m3-which-signed-orbit-can-occur) computes it in the free group on admissible lines. Fix the entire list of signatures, starting line and twists. Suppose two contributions end on the same signed orbit $F$. The previous signed orbit must be
$$
 \operatorname{tail}F+e,\qquad
 e=\sigma(s')-\sigma(\operatorname{tail}F)
$$
by T2, with addition in length one. Thus both the previous signed orbit and the cut are determined. Repeat to the seed. On this unique signed path the starting marks and the twists determine each following mark, and every surviving arrow has coefficient one. This proves injectivity of forgetting the marks on the support and coefficient one there. It includes both branches of a balanced pair, with no need to recover a painting from the final diagram. In particular, testing **one** candidate signed orbit requires only a reverse pass on signatures and a forward pass on marks. Independence of the simple classes in M1 makes this a proof in the full group, as in [Proposition 4.10](../../../CombUnipotent/Homogeneous/Proposition410.lean).

## H4. Existence of a surviving path

Here we give the short nonvanishing argument using the project's proved finite painting facts. The final conclusion also has a direct Lean proof [`paint_ne`](../../../CombUnipotent/Homogeneous/PaintFibre.lean). For starred paintings the encoded diagram is a single generator in [`paint_fibre`](../../../CombUnipotent/Homogeneous/PaintFibre.lean), and the next step is exactly its tail by H1. It suffices to discuss the four ordinary types.

For $B$ or nonempty $D$ let $(a,b)$ be the [corrected tail signature](../../../CombUnipotent/MYD/TailCorrection.lean) and $z$ the last letter in layer order. The contributions of $r,s,c,d$ are $(2,0),(0,2),(1,1),(1,1)$. Use the extra $B$ letter at the boundary and the corrected $D$ replacement. The finite tail rules give the following facts.

* The total $a+b$ is positive and even. The condition $a=0$ is equivalent to $z=s$. If $z=d$ both coordinates are positive. The outer bit $\varepsilon_\tau$ is zero exactly for $z=d$. The condition $b=0$ requires the **whole** tail to consist of $r$.
* Suppose there are two steps from the inner orthogonal painting to this one with intermediate signature $(l,l)$. Write $(u,v)$ for the inner signature and $(P,Q)$ for the outer signature. The [two-step tail identities](../../../CombUnipotent/MYD/StepData.lean#L140) are $a=P-2l+v$, $b=Q-2l+u$.
* If the two middle rows tie, the [balanced image condition](../../../CombUnipotent/MYD/BalancedTail.lean) says that the inner tail letter is $d$, or it is $r,c$ and the outer tail contains $s$ or $c$. For a single $C,M$ step with a tie, the [descent image test](../../../CombUnipotent/MYD/CycleNonzero.lean) gives an orthogonal source with last letter different from $s$.

We prove simultaneously that the orthogonal cycle is nonempty, a positive cut in its first coordinate is possible exactly when $z\ne s$, and a positive cut in its second is possible exactly when $z=d$. Each test is existential over the cycle. The empty $D$ case only requires nonvanishing. At a seed or a [single step](../../../CombUnipotent/MYD/CycleBase.lean) the assertions follow on the unique leading pair. For the latter the pair is $(P,(-1)^{\varepsilon_\tau}Q)$, with $P=a$ and $Q>0$ if $\varepsilon_\tau=0$ by the single-step signature calculation. In empty $B$ these pairs are $(1,0)$ and $(0,-1)$ with tail letters $c,s$, respectively.

For two steps, call the inner cycle $L$. If the intermediate pair is strict, every inner term survives. Apply the prescribed determinant, then prepend the nonnegative balanced pair of M3, apply $T$ with the combined exponent below, prepend $(a,b)$ and apply the outer twist. Every leading pair is $(a,(-1)^{\varepsilon_\tau}b)$. This gives the three tests by the first tail rule. If the intermediate pair is balanced there is no primitive pre-twist. For a cut in the first coordinate the outer augmentation is $(a,b-1)$ and for one in the second it is $(a-1,b)$. Indeed if the residual count of the cut is $(i,j)$, the shortened inner signature is $(u-i,v-j)$. The heads of the intermediate diagram count $(l-u+i,l-v+j)$ by alternation, so M3 gives $(a-j,b-i)$. An inadmissible augmentation contributes zero.

In both calculations the two powers of $T$ on the intermediate type combine to
$$
 \frac{a-b}{2}\pmod 2 .
$$
In type $D$ subtract $(P-Q-u+v)/2$ from the sum of $(u-v)/2$ and $(P-Q)/2$. The result $u-v$ is even. For $B$ both numerators in the sum acquire $+1$, so the difference is $u-v+1$, again even. This proves the corrected (11.10), also used in [the two-step recursion](../../../CombUnipotent/MYD/CycleRecursion.lean).

In the balanced case the first cut is available by induction and the image condition. If $b\ge1$, it supplies a term and permits the next first cut exactly when $a>0$. If $b=0$, then $a\ge2$ and the second cut was available by the image condition. It supplies the required term with first coordinate $a-1>0$. A next second cut is impossible unless $z=d$ by the outer twist. For $z=d$, if $b\ge2$ use the first branch. If $b=1$ the outer tail already contains a $d$ and cannot also contain $s$ or $c$. The second branch is therefore available, with $a-1\ge0$ and $b>0$. This proves all three tests, including [Proposition 11.8](../../../CombUnipotent/MYD/OrthogonalTests.lean).

For $C,M$ a strict step always preserves a nonempty cycle. At a tie the orthogonal source has last letter different from $s$ and there is no pre-twist. Thus the first cut supplies a term. This completes nonvanishing. The finite diagram proof uses neither the assertion about primitive ideals in 4.6 nor an external nonvanishing theorem for theta lifts.

## H5. Integral and full histories

At the seed set $I_\tau=S_\tau=A_\tau$ equal to the indicated one-dimensional representation, using the pair module for $A_\tau$. At a positive step write $\alpha$ for the input twist, $\beta$ for the output twist and $\vartheta$ for the geometric lift. Define
$$
 \begin{array}{ll}
 I_\tau=\beta\otimes\Theta_{\rm int}(\alpha\otimes I_{\tau'}),&
 S_\tau=\beta\otimes\Theta_{\rm sm}(\alpha\otimes S_{\tau'}),\\
 A_\tau=\beta\otimes\Theta_{\rm alg}(\alpha\otimes A_{\tau'}),&
 P_\tau=\beta\otimes\vartheta(\alpha\otimes P_{\tau'}).
 \end{array}
$$
For $I$ use the contragredient pairing on the preceding radical quotient and the normalized oscillator, with an arbitrary positive choice of Haar mass. Write $Z_K$ for the compact-finite part of a smooth representation.

We first construct $I_\tau$ and compute its bound and cycle together. At a seed the cycle is the given character since the Lie algebra is zero. The coefficient estimate holds with exponent zero on this finite group. Assume that the previous $I$ is $\mathcal O'$-bounded, has cycle $P_{\tau'}$ and has the claimed preceding growth exponent. Put $\nu=\nu_s(N)$, $\nu'=\nu_{s'}(n)$, and $\delta_{\rm est}=2$ in ordinary type, $4$ in starred type. Suppose first there are at least two rows. Put $t=R-x-y+\lambda_s$, the size after two deletions. The induction exponent on the source is $\mu=t-\nu'$. By substitution in [the six constants](../../../CombUnipotent/Analysis/Parameters.lean),
$$
 D=\mu+N-\nu'=x-y+\delta_{\rm est}\ge\delta_{\rm est}.
$$
In [E2](equality.md#e2-corrected-analytic-estimates) this means $\mu+\kappa+1=D$ except for $C^*$, where it is $D-2$. Both are positive, including equal rows. Also $L(D)=0$. For one row the source has dimension zero or one, hence is compact and finite. Any exponent gives the same bound there, so choose $\mu$ large enough for both tests. This avoids a fictitious second deletion. The calculations agree with [`step_range`](../../../CombUnipotent/Howe/StepRange.lean) and the project's [growth proof](../../../CombUnipotent/Howe/StepEstimate.lean).

By corrected 6.12 the quotient comes with its smooth paired representation and exponent $n-\nu$. By H2 and 10.2 its top class is precisely $P_\tau$ and it is $\mathcal O$-bounded. This proves the induction for the integral history. In particular we have not applied 6.12 to the previous full history. Each smooth space used here has the project Casselman–Wallach property by the [integral construction](../../../CombUnipotent/Howe/StepRow.lean) and [closure of full lifts](../../../CombUnipotent/Analysis/NativeClosure.lean).

The conclusion holds for every [`Iterates` realization](../../../CombUnipotent/Howe/IterateRelation.lean). One may first choose the bounded pairing at each step by [`continue_integral`](../../../CombUnipotent/Howe/IterateExistence.lean). To compare a different allowed choice use [transport of radicals](../../../CombUnipotent/Howe/IterateRadical.lean). Indeed, after matching the source and the normalized oscillators, on a compact-finite dual test both pairings give the same functional after changing the dual test. For a finite set of compact types this follows from nondegeneracy, averaging against the dual types and finite multiplicity. The matched functional agrees on every vector by the corresponding compact projections. The Haar and normalization factors multiply the entire matrix integral by nonzero scalars. Compact-finite tests are dense by V1, and pure tests span a dense subspace of the completed tensor product. Continuity gives equality of the radicals and hence an intertwining isomorphism of the quotients. Induction gives [uniqueness of the integral label](../../../CombUnipotent/Howe/IterateUnique.lean). This comparison does not transfer a bound to an unrelated pairing by assumption.

There is a chain of surjective pair maps
$$
 A_\tau\twoheadrightarrow (S_\tau)_K
       \twoheadrightarrow (I_\tau)_K .
 \tag{H5}
$$
For the first arrow use the preceding surjection, tensor with the polynomial model and take the source relations. Cokernels preserve surjections. Then use the first map of [V6](passage.md#v6-the-analytic-projections). For the second arrow there is a direct construction even without an openness result for the tensor functor. Compose the preceding smooth map on the source with the identity on the oscillator and pass to the full smooth quotients. Pure classes lift, so the image is dense. Compose with the integral projection on the previous integral input. The resulting continuous map still has dense image. Since the target has finite compact multiplicities, its compact-finite restriction is surjective by V6. Starting at the identity this proves the asserted comparison recursively. On the actual project spaces [`Iterates.quotient`](../../../CombUnipotent/Howe/IterateProperties.lean) also supplies the open quotient for every normalized choice. Twists act on both sides of each arrow.

The full algebraic recursion has finite length at each stage by [V5](passage.md#v5-the-common-relation-space). Apply the bound and upper estimate [J6](regular.md#j6-the-two-kernels-of-the-upper-bound) and positivity of T1 by induction. They give $\mathcal O$-boundedness and $\operatorname{AC}(A_\tau)\preceq P_\tau$. Subquotients inherit the bound. By (H5) and exact additivity,
$$
 P_\tau=\operatorname{AC}(I_\tau)\preceq
 \operatorname{AC}(S_\tau)\preceq
 \operatorname{AC}(A_\tau)\preceq P_\tau .
$$
All differences are effective and hence zero. This proves the result, including the analogue for any intermediate quotient. The same reasoning applied to the kernels of the given maps gives zero top cycle for each. The independent argument [K1–K4](strictness.md) also proves the algebraic equality without any smooth comparison.

For the shortest implementation aimed only at (3.16), use [`full_upper`](../../../CombUnipotent/Howe/ProjectionEstimate.lean) on the actual full row and the second arrow of (H5), followed by the integral computation. The upper theorem already gives a marked reading for the full row. On the full class group one can instead start with (H5) and the upper bound, and obtain the marked reading only **after** equality to $P_\tau$.

## H6. A separate calculation for one row

This proof for [#361](https://github.com/jiajunma/unipotentrepn/issues/361) is independent of the use of 7.12. For a source of dimension zero the joint space is zero, the oscillator is a line, and the matching seed cancels its source action. Apply the output twist. The target shape in H2 is zero and the associated cycle is this character. This includes the source deck group of order two.

The remaining case is $M$ with $N=2r>0$, and a source orthogonal line of sign $\sigma$. Put $b\in\{0,1\}$ equal to the exponent of the **combined** input character on its reflection, the negative-seed bit plus the pre-twist bit modulo two. The [actual smooth quotient](../../../CombUnipotent/Howe/OneSpace.lean) is the reflection eigenspace of eigenvalue $(-1)^b$ by the compact projector. Its integral quotient is identical by inserting that projector in the nondegenerate pairing. The reflection fixes the vacuum and negates the linear variables of
$$
 X=\operatorname{Hom}(W_{-\sigma},V_\sigma)\simeq\mathbf C^r .
$$
Consequently the parity-$b$ polynomial image in V3 injects into this eigenspace. It is precisely the compact-finite part. In fact it consists of compact-finite vectors, it is dense after applying the same projector to the dense polynomial image, and projecting to any finite set of target compact types gives the whole finite-dimensional isotypic sum by V6. In particular the powers $z_1^{2j+b}$ for $j\ge0$ witness infinite dimension directly.

Filter by polynomial degree at most $2j+b$ for $j\ge0$. By V4 the leading action is by the quadratic coordinates of $z^*z$. In dual bases of the two target grading spaces and a unit vector of the source line the only nonzero block is the symmetric rank-at-most-one matrix of products $z_i z_j$ up to a common nonzero scalar. Its coefficients generate the entire even polynomial ring $R$. The even module is $R$, and the odd module is generated over $R$ by $z_1,\ldots,z_r$. This proves goodness of the filtration. The image is exactly the symmetric matrices of rank at most one in that block since every nonzero symmetric rank-one matrix factors as a scalar times a column times its transpose, and the scalar has a complex square root. Evaluation on the image identifies its reduced coordinate ring with $R$. The nonzero points give a single signed orbit of shape $(2,1^{2r-2})$ with two-chain bottom sign $\sigma$.

On $z_j^2\ne0$ the odd module is free on $z_j$ by $z_i=(z_i z_j/z_j^2)z_j$ and the domain property. Thus both parities have exactly one layer of rank one there. If a stabilizer element $k$ fixes $z^*z\ne0$, then $zk^{-1}=\epsilon(k)z$ for $\epsilon(k)=\pm1$ by rank-one factorization. This is also the sign on the bottom line, by taking adjoints. The fibre character is $\zeta(k,1)\epsilon(k)^b$ by evaluation at $z$. Dividing by $\rho$ of M1 gives precisely the bit
$$
 b+\frac{p'-q'+1}{2}\pmod2
$$
at that two-chain. The rest of the signed data consist of $r-1$ singletons of each sign. The formula agrees with M4 for both source signatures and both choices of $b$.

For a shorter verification using the existing upper estimate, infinite dimension already rules out support only at zero. Indeed finite generation would then give a symbol killed by a power of the origin ideal, hence finite-dimensional, forcing finite dimension by a good filtration. Some top coefficient is therefore positive. The upper class is a single simple line on the indicated orbit, so this forces equality in the full group.

## H7. What the cycle determines

H3–H5, followed by the optional final determinant on $B$ and nonempty $D$, give nonzero multiplicity-one cycles on pairwise distinct signed orbits for each constructed label. By (M1) equality of these geometric classes is equivalent to equality of the full tables of marked coefficients. Here are the precise finite results of §11 already available in this project and their uses.

| Finite theorem | Application to the actual classes |
|---|---|
| [Orthogonal recovery](../../../CombUnipotent/Homogeneous/OrthogonalRecovery.lean), using [11.12](../../../CombUnipotent/MYD/Determinant.lean) | For two $B$ labels or two nonempty $D$ labels at fixed input and signature, equality gives the outer determinant bit and the painting bit $\varepsilon_\tau$. Empty $B$ is included. |
| [Symplectic and starred recovery](../../../CombUnipotent/Homogeneous/Proposition413.lean) | For $C,M,D^*$ equality gives the ordered signature after descent, and in $C,M$ gives the first selection bit. At empty $D^*$ use the formal descent to $[1]$. |
| [Fixed-signature bijection](../../../CombUnipotent/Homogeneous/Proposition411.lean) | When no designated pair of dual rows is positively balanced, each label gives one admissible line. All such lines occur exactly once, with the determinant bit included precisely for $B$ and nonempty $D$. Empty fibres are allowed. |

For the last row, H2 gives no branching and H4 gives existence, so one gets one term. To restrict the project's finite bijection to the desired signature, the diagram of an output determines that signature by counting its alternating boxes. Thus every preimage of a diagram in the fibre already has the required signature. The corrected interval in H1 is necessary for the parameter descent. The tail-signature inference of 11.10 requires $r_3>r_5$ if $r_2=r_3>0$. For a quasi-distinguished orthogonal list the [first designated pair](../../../CombUnipotent/MYD/TailRecovery.lean#L15) is $(2,3)$, so the premise of the extra condition is already excluded. This justifies the restricted use in 11.13. Outside that range see the [sharp tail test](../../../CombUnipotent/MYD/SharpTailRecovery.lean).

These implications prove the cycle assertions on the constructed family needed for 5.2–5.3. Extending them to **every member of the packet** uses identification and exhaustion of that packet. See [HC1](identification.md#hc1-all-projections-at-a-painted-row) for the projection test, [OD3](ordinary.md#od3-filling-the-bound-and-passing-to-smooth-classes) for the quasi-distinguished case and [PC6](exhaustion.md#pc6-the-packet-statements) for the count at all good signatures. A nonzero representation supported on a smaller orbit has zero top class at a larger bound. Consequently the vanishing of the kernel classes in H5 alone does not assert injectivity of the projections. The distinction separates the cycle calculation from the general simple-factor test of 10.8 and the remaining representation assertions in [#316](https://github.com/jiajunma/unipotentrepn/issues/316).
