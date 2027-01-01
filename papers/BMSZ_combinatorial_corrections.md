# Combinatorial errata and formalization concordance for the two BMSZ papers

Page numbers, equation numbers and theorem numbers for Construction follow the [published JAMS version](https://doi.org/10.1090/jams/1082)
published online on September 21, 2026, with the main text numbered from page 1. Counting continues to follow
[Counting and reduction v4](BMSZ_counting_reduction_v4.pdf).
The [blueprint PDF](../docs/blueprint.pdf) and the [blueprint browsable by label](https://jiajunma.github.io/unipotentrepn/reader.html)
use the same TeX source files.
The [combined errata](BMSZ_correction.pdf) ([TeX](BMSZ_correction.tex)) can be read directly. The integral section can also be downloaded separately as the
[integral errata](BMSZ_integral_correction.pdf) ([main text TeX](BMSZ_estimates.tex)).

| Location | Conventions retained | Changes |
|---|---|---|
| JAMS pp. 19, 76, Definition 3.14, §11.2, Counting §10.5 | Recoloring positions and colors in the exceptional case of type D | When invoking Lemma 3.12 and defining the tail column, require $P(i,1)\in\{r,d\}$ for all $c_2(\iota)\le i\le c_1(\iota)$, in agreement with Counting §10.4(a) |
| JAMS pp. 24–25, after (4.10), (4.11)–(4.12) | $J,L$ in Lemma 4.1, the bilinear adjoint in (4.10), $J_W,L_W$, (4.13) | Multiply the form on Hom by $d$, take $-i$ for the annihilation space, and reverse the signs in both commutation relations accordingly |
| JAMS pp. 26–27, 58, Lemma 4.3, §4.3, Lemma 8.21 | The central character $e^{it}$ and (6.3) on pp. 32–33, the differential identity in Lemma 8.23 on p. 59 | Take $-id\lambda$ as the eigenvalue on the image space, invert the character on the target side, and take $iL_W$ for the middle vertical arrow |
| JAMS p. 60, after (9.1) | The fourth normalization condition of positive definiteness | Delete the assertion that “the first three conditions imply the Hermitian property” |
| JAMS p. 66, before (9.29) | The marked truncation (9.26) on p. 65 | Define truncation directly on nonnegative row counts, return zero for out-of-range values, and delete the assertion that “it generally descends via (9.27)”. Retain both terms in Proposition 10.5(b) on p. 71 |
| JAMS p. 66, (9.31) | The source signature and first-column signature before truncation for $B,D,C^*$ and $\Lambda_{\delta/2,\delta/2}$ | Add $\delta$ to each of the two entries in the augmentation. The original formula adds $\delta/2$ to each. Good lifts are unchanged |
| JAMS p. 67, (9.32) | (9.16), augmentation and truncation conditions on pp. 63–64 | Change only the exponent for $B\to M$ to $(p'-q'+1)/2$ |
| JAMS pp. 67–68, after (9.35) | The grouping of real forms in (9.36), (9.37) | [Move $C^*$ to the second complex table.](BMSZ_JAMS_review.pdf#page=7) Both tables give the same columns for $D^*$ |
| JAMS p. 68, last line of (9.37) | The coefficient 2, the truncation subscript and $(1,1)$ | Change both numbers in the last pair to $(-1-\delta_0)/2$ |
| JAMS p. 77, (11.10) | The order of operations in (11.11)–(11.14) | Remove the extra $+1$ in type B, giving $(p_t-q_t)/2$ as in type D |
| JAMS pp. 80–81, Lemma 11.10 | The derivations for the strict and equal-row branches | If $r_2=r_3>0$, add the hypothesis $r_3>r_5$. Lemma 11.13 on p. 82 already satisfies it |
| JAMS p. 82, Lemma 11.14 | The orbit and choice set of the marked diagram | In $\mathrm{MYD}$, change $\check{\mathcal O}$, $\check{\mathcal O}''$ to $\mathcal O$, $\mathcal O''$, respectively. At the end of the proof, change $\wp\in\mathrm{PP}_\star(\check{\mathcal O})$ to $\wp\subseteq\mathrm{PP}_\star(\check{\mathcal O})$ |
| JAMS p. 84, (11.25) | The exponent for $C$, with both branches using the signature before truncation | For $M$, likewise use $(p'-q'+1)/2$ from (9.32) |
| JAMS p. 87, (11.37) | The type and orbit of the cycle after descent | Change the right-hand side of the equality to $\mathrm{MYD}_{C^*}(\mathcal O')$, identified below with $\mathrm{SYD}_{C^*}$, where $\mathcal O'$ is the BV dual of the dual partition after descent |
| JAMS p. 94, Appendix A.2, after (A.6) | The definition of $V_S$ and the parameters of A.7 | Write $\dim V_S=\max(\dim\ker X_0-\dim E,0)$ consistently |
| Counting before (2.17) | The labels in Definition 2.24 and the signature in (2.17) | Change $\{\alpha\}$ to $\{\gamma\}$ in the counting notation |
| Counting Corollaries 2.2, 5.4, Proposition 3.33, v4 (3.23)–(3.24) | Weighted Theorems 2.1, 5.3 and the support in Definition 3.34 | Retain stabilizer multiplicities for general parameters. Use the [dominant dual-orbit parameter](BMSZ_review_decisions.pdf#page=2) $\nu=\check h_{\check{\mathcal O}}/2$ for JEMS (3.13)–(3.14) and the two unweighted corollaries |
| Counting §4.3, p. 32, before (4.13) | The second differential condition, Definition 4.2 and (4.13)–(4.14) | Change $\xi_{\mathfrak b'}(\beta)$ in the first condition to $\xi_{\mathfrak b'}(w\beta)$ |
| Counting proof of Proposition 7.4 | The count for the quaternionic general linear group | Cite Proposition 7.2 as well |
| Counting §6.1, pp. 40–42 | The orientations in (6.4)–(6.7) and the direct sum in (6.13) | Before (6.4), write the top-degree pairing as $\det[\langle u_i,v_{m+1-j}\rangle]$, $m=\dim V$. For $m=2n$ with $n$ odd, the original formula gives the orientation in (6.7) self-pairing $-1$ |
| Counting §6.2, pp. 43–44 | (6.14)–(6.18) and all counts | After (6.15), the bad rows of $A^{\mathbb R}$ retain the parity of the original rank. Add $\widetilde A$ for odd $n$ to the first entry of both lattice coset tables |
| Counting Proposition 8.2, p. 53 | The entire type $D$ term is restricted to $W'_{n_g}$ at the end | Change $W'_c$ to $W_c$. See the [proof through Theorem 2.27](BMSZ_counting_D.pdf) |
| Counting §8.2, p. 53 | The lists of real and imaginary roots | Add $\pm e_i\pm e_j$ ($2t<i<j\le 2t+a$) to the real roots and write the imaginary short roots as $\pm e_k$. The real Weyl group and sign formula are unchanged |
| Counting §8.2, p. 54 | The summation indices in Propositions 8.1, 8.2 | Add $n_b-c-d\le 2t$ to the range of $(c,d)$ |
| Counting §§8.1–8.4 | (6.5), (6.7), (8.2), (8.4), (8.8) and (8.10) | When inducing directly to $W'$ in Propositions 8.1, 8.2 and (8.16), conjugate the embedding of $H_t$ by $(1,-1)^t$. When $\lvert\sigma\rvert=t>0$, the constituent containing $\eta$ under this embedding is type I. Take the trivial representation in rank zero. Use (8.5) on the diagonal with nonnegative coordinates. In type $\widetilde C$ use I off the diagonal by convention |
| Counting Definition 8.5, pp. 57–58 | (8.6), (8.7) and the colors allowed on both sides | Add the condition in Definition 2.24(1) that the two diagrams have the same set of dotted boxes |
| Counting proof of Proposition 8.6, p. 59 | The Weyl group of the bad part in type $D^*$ and its induction | Keep $\widetilde\tau_b=(\mathcal O'_b,\mathcal O'_b)$ as printed. Following Proposition 8.1, take $C_b=\operatorname{Ind}_{H_{n_b/2}}^{W'_{n_b}}\eta$ and remove the subsequent restriction |
| Counting Proposition 9.3, pp. 61–62 | The proposition and the orbit bound | Delete the single-orbit assertion. First select a subquotient using a fine type, then deduce irreducibility from multiplicity 1 once the count is exhaustive |
| Counting §10.5, below (10.7) | $k$, the colors of the tail column and the ordering rule | Use $(\imath_\wp,\jmath_\wp)$ for the painting and $(\imath_\emptyset,\jmath_\emptyset)$ for the printed column bounds |
| Counting §10.6, Proposition 10.11, pp. 72–73 | The tail polynomial, both kinds of recurrence and the algorithm for the total count | Use $c_1(\mathcal O)-2k=r_2(\check{\mathcal O})-1$ for the common exponent in both branches |

The integral errata concern Lemma 6.8, Proposition 6.12 and Lemma 6.13 on pp. 36–37, Proposition 7.4 on pp. 39–40,
Lemma 7.11 on pp. 45–46, the passage before (10.4) on p. 72 and the final paragraph of the proof of Theorem 10.9 on p. 74.
See [Integral estimates and counterexamples](https://jiajunma.github.io/unipotentrepn/reader.html#chap:integration).

## 1. Real forms and markings

Let $\epsilon$ denote the symmetry of the bilinear form, with $d=\dot\epsilon$.
On a single space, $J$ is antilinear, $L$ is complex linear, $J^2=\epsilon d$, $L^2=d$,
$JL=LJ$. Take $a=1$ or $i$ so that $a^2=d$, and write $S=L/a$.
The positive definite Hermitian form is $h(x,y)=B(Lx,Jy)$, and the form with signature is
$H(x,y)=aB(x,Jy)$. The two satisfy $H(Sx,y)=h(x,y)$.
The real group is the subgroup of the isometry group commuting with $J$. On the real Lie algebra, $\theta=\mathrm{Ad}(L)$ gives the
Cartan decomposition. The only nilpotent element in the real $\mathfrak p$ is zero. The diagram parametrization uses the complexified negative eigenspace.

Let $V$ be the target of the lift, $V'$ the source, and $W=\mathrm{Hom}(V,V')$. Retain
$J_W f=J'fJ^{-1}$ and $L_W f=L'fL=iS'fS$. Adopt

$$
\Omega(f,g)=d\,\mathrm{tr}(f^*g),\qquad \mathcal X=\ker(L_W+i).
$$

When $d=-1$ and $f\ne0$, the bare trace gives a negative value in the positive definiteness test.
In the above polarization, $S'f=-fS$ and $Sf^*=f^*S'$, so descent preserves the row signs at the kernel end.
For the precise propositions, see [forms.tex](../lean/blueprint/src/chapters/forms.tex) and
[HoweTrace.lean](../lean/CombUnipotent/Classical/HoweTrace.lean).

**Only one inference needs to be deleted after (9.1).** Retain the fourth condition and $J,L$ on the standard module.
If $B_n$ satisfies all the normalization conditions, $iB_n$ satisfies the first three, but the corresponding diagonal value is nonzero and purely imaginary.
With the fourth condition added, the allowed forms are precisely the positive real multiples of $B_n$.
See [Positive definite normalization of the standard module](https://jiajunma.github.io/unipotentrepn/reader.html#lem:hom_positive).

**(4.7), (9.16) follow the published version.** When $d=-1$, the positive graded component is $\ker(L-i)$.
On the [double cover](https://jiajunma.github.io/unipotentrepn/reader.html#thm:half_47)
write $z^2=\det(g|_{V_+})$. The genuine half-determinant is $z$, and the fiber character must first be divided by $z$
before the row markings can be read off on the matrix group. Lean proves the [Levi decomposition of the stabilizer](https://jiajunma.github.io/unipotentrepn/reader.html#thm:half_levi)
and [the equivalence of the two ways of reading the determinant](https://jiajunma.github.io/unipotentrepn/reader.html#thm:hom_char).
In the model of the stabilizer representation, the [marking](https://jiajunma.github.io/unipotentrepn/reader.html#thm:hom_916)
is independent of the choices of representative and triple. Surjectivity uses the nonemptiness condition on p. 64.

[Weights.lean](../lean/CombUnipotent/Classical/Weights.lean) computes the traces of the two actions on
$\mathcal X$. Assuming the differential identity for the vacuum character in Lemma 8.23, the exponent on the target side is
$-(p'-q')/2$. The genuine convention for $M=\widetilde C$ subtracts a further $1/2$.
From $T^2=1$ we obtain $T^{-(p'-q'+1)/2}=T^{(p'-q'+1)/2}$.
The ordinary term and both split terms use the source signature before truncation. The reverse direction $M\to B$ still uses
$(p-q+1)/2$. For details, see [PBP.marked_lift_BM](../lean/CombUnipotent/Classical/Marking.lean).
In rank one, the row of the orbit is $(1,0)$ and the marking is $(-1,0)$.

The old and new recurrences also correspond term by term via [AC.fold_relabel](../lean/CombUnipotent/MYD/Relabel.lean)
. The row lengths at which $R_B$ reverses both signs are $3,5\bmod 8$, and those for $R_M$ are
$2,4\bmod 8$. They leave the underlying signed Young diagram unchanged. When the type B exponents of the two lifts
are added, the only extra term beyond half the tail difference is $p''-q''+1$, which is even.
[TwoStep.lean](../lean/CombUnipotent/MYD/TwoStep.lean) and
[FirstPair.lean](../lean/CombUnipotent/MYD/FirstPair.lean) give the termwise computation and the computation for the entire column,
including the rearrangement of the two split families.

**Whether (9.29) can be obtained by forgetting markings.** Write $U$ for (9.27) and $z$ for a valid truncation marking of length one.
A linear operator $P$ on signed diagrams satisfying $P U=U\Lambda_z$ on the entire group of marked diagrams exists
if and only if the type is one of $C,M,C^*,D^*$ or $z=(0,0)$.
For nonzero $z$ in types B, D, it suffices to compare the two marked diagrams $[z]$ and $[-z]$ of length one. They coincide after forgetting markings.
Truncating first gives the basis vector of the empty diagram for the former and the zero vector for the latter. Thus there is no solution even if $P$ is allowed to be an arbitrary function.
[Typed truncation](../lean/blueprint/src/chapters/nonvanishing.tex) gives proofs in both directions.
Proposition 10.5(b) in the published version already combines the two twisted terms. For the required identity, see [Double lifting](../lean/blueprint/src/chapters/matching.tex).
A rank argument extending from admissible markings to general stabilizer fibers must also be supplied here. A general fiber need not decompose into admissible lines.
For rank $r$ on a fixed orbit, the prescribed character in the naive lift cancels the action of the covering kernel, and the quotient fiber has rank $r$.
In defect one, after accounting for the vacuum character, the involution of the complementary group $\mathrm O(1)$ is $T$. The two quotients for the original term and the determinant-twisted term
retain the positive and negative eigenspaces of $T$, respectively, so their ranks sum to $r$. If the intermediate group is of type B, D,
the first matching is surjective, and the second stabilizer can be paired with the identity of the source group on the first fiber. Each of the two possible row insertions contributes $r$.
In the quaternionic case where both steps are naive, sum over the original signatures. For details, see [Taking ranks of general fibers](../lean/blueprint/src/chapters/bundle_rank.tex).
The Lean proofs in this section start from representatives satisfying the type, column conditions and kernel action. Comparing all terms of the actual lift and their multiplicities
with this quotient fiber construction still requires a separate proof.
The proof of Lemma 10.6 on pp. 71–72 requires applying (10.2)–(10.5) separately to the two terms. Both differences are effective, and their sum is zero after forgetting markings,
so each term is zero. For details, see [Integral comparison](../lean/blueprint/src/chapters/estimate_dependencies.tex).

**The augmentation amount in (9.31).** Below, for $B,D,C^*$, use the source signature $(u,v)$ before truncation,
the source first-column signature $(\alpha,\beta)$ and the target signature $(p,q)$. Set $\delta=2k$.
After truncation by $\Lambda_{k,k}$, subtract $(k,k)$ from each of the first two pairs.
If the newly added first pair is written as

$$
  (p-u-\beta+b,\ q-v-\alpha+b),
$$

then every nonzero output has signature $(p+b-2k,q+b-2k)$. Thus for any surviving term,
the output signature is correct if and only if $b=2k=\delta$. For positive defect, $b=k$ in the printed formula falls short by $(k,k)$.
For a good lift, $\delta=0$, and the two formulas coincide exactly.
The [proof for the full families of types B, D](../lean/CombUnipotent/MYD/TypedThetaTarget.lean) takes $p,q\ge k>0$,
with $p+q$ of the parity required by the target type, target column heights $[p+q]$ and source column heights $[2k]$.
The source has only $(k,k)$ at length one. Both formulas give nonzero results, and the printed formula gives $(p-k,q-k)$.

For $C^*$, two modes of failure must also be distinguished. First, without requiring regularity, take $k=2r>0$,
with both source and target having column heights $[2k]$ and signature $(k,k)$. The printed formula gives the empty diagram with coefficient one, which lies outside the target group.
In the regular positive-defect case of Definition 8.6, $c_1=c_2$, and the sum of the first pair in the printed formula is $-2k$,
so all terms are killed. For every $k>0$, take target column heights $[2k,2k]$ and source column heights $[4k]$,
with signature $(2k,2k)$ on both sides. The target has the marking $(k,k)$ only at length two, and it indeed descends to the source diagram,
with the corrected formula giving coefficient one. See [Regularity and descent](../lean/CombUnipotent/MYD/StarMarkRegular.lean)
and [Two modes of failure](../lean/CombUnipotent/MYD/StarMarkErratum.lean).
This step proves the signature, shape and coefficient. Identification with the geometric lift and the space of coinvariants still requires representation theory.

**The isolated effect of (11.10).** Fix the corrected internal lifts and add the extra $1$ from the printed version only in the two-step formula for B.
Both coordinates at row lengths congruent to 3 modulo 4 change sign simultaneously, and the cycle obtained by forgetting markings is unchanged.
If $r_{4j+2}=r_{4j+5}$ for every $j\ge 0$, the marked cycles also coincide.
This is equivalent to the multiplicity of every positive row length being divisible by 4 after removing the first row.
Otherwise the old and new marked supports are disjoint. This test differs from simultaneously changing the exponent in (9.32) throughout the entire chain.
See [The two-step formula with integer coefficients and the endpoint](../lean/blueprint/src/chapters/nonvanishing.tex).

## 2. Minimal revision of the tail column

In Counting §10.5, use the selected shapes for the paintings and the pair for $\wp=\emptyset$ for the bounds, as in
[the JEMS reading of (2.12)](BMSZ_review_decisions.pdf#page=3). In type $B$ this gives $c_1(\imath)=r_2/2$.
In nonempty type $D$ it gives $c_1(\jmath)=(r_2-1)/2$. The empty type $D$ tail is $d$.

In type $D$ on JEMS p. 96, change the boundary $r$ to $c$ precisely when all three conditions hold.

$$
\begin{aligned}
&r_2=r_3>0,\\
&\mathcal P(i,1)\in\{r,d\}\quad\text{for all }c_1(\jmath)<i\le c_1(\imath),\\
&\bigl(\mathcal P(c_1(\jmath)+1,1),\mathcal P(c_1(\jmath)+1,2)\bigr)=(r,c).
\end{aligned}
$$

Only the middle condition changes. When $r_2=r_3>0$, the pair $(2,3)$ is balanced, so
$c_2(\imath_\wp)=(r_3+1)/2=c_1(\jmath)+1$ and $c_1(\imath_\wp)=c_1(\imath)$.
This gives the interval in case $D$(a) on JEMS p. 94. In the first row of this interval, the box to
the left of $c$ contains $r$ or $d$. Deleting every $d$ leaves a Young diagram, so the box contains
$r$. This explains why the printed boundary pair stays the same.

The following tests concern the alternative reading in which the bounds use the selected shapes as well.
On that reading the length differs from $k$ by exactly
$\mathbf 1_{(2,3)\in\wp}(r_2-r_3)/2$ boxes. When the pair is selected, these are extra boxes.
When the pair is unselected, the type B multiset is correct. In type D, if a $c$ is already present,
endpoint recoloring must not insert another $c$. In that case the printed formula would give exactly two occurrences of $c$.
[The criterion for an arbitrary choice](../lean/CombUnipotent/CountingProof/PrintedTail.lean) and
[existence and uniqueness of the tail column](../lean/CombUnipotent/CountingProof/TailLegality.lean)
prove the sufficiency of the two checks above. Whenever the selected bounds give a legal tail column of $k$ boxes, it agrees with the one obtained from the fixed bounds.

**Row-length criterion for the type D endpoint rule.** Fix a type D partition of good parity and any legal choice $\wp$.
The original paintings in Construction are taken on the special shape, with $\wp$ serving only as a label.
The original descent has a two-element fiber if and only if some original tail column contains two $c$'s, and equivalently if and only if

$$
 r_2=r_3>0,\qquad r_1\ge r_2+4.
$$

In Counting the same endpoint obstruction occurs. Reading the bounds on the selected shapes also changes the length
in (10.7) when $(2,3)$ is selected. With that reading and the endpoint test, the formula gives a legal tail column for every painting for this choice if and only if $(2,3)\notin\wp$ and the above obstruction is absent.
That reading works for all choices if and only if $r_3=0$, or $r_2=r_3$ and $r_1\le r_2+2$.
See [the shape criterion for the endpoint obstruction](../lean/CombUnipotent/MYD/EndpointShapeTail.lean)
and [the proofs concerning descent and fibers](../lean/blueprint/src/chapters/recovery.tex).

For example, for $(2,2)$ of type $B^+$ take a single row $sr$ in the right diagram, and for $(3,3,1,1)$ of type D take two rows $sr$ in the left diagram,
selecting only $(2,3)$ in both cases. The original formula gives $c,s$ and $s,s$, respectively, each of which should have only one box.
The corrected results are $c$ and $s$, respectively. For the counterexamples and the proof of the length for an arbitrary choice, see
[SelectedTail.lean](../lean/CombUnipotent/CountingProof/SelectedTail.lean).

For $\check{\mathcal O}=(5,1,1,1)$ of type D, write the two left diagrams by columns as $(rcd,c)$ and
$(srd,r)$, with both right diagrams empty. Both have signature $(5,3)$ and $\varepsilon=0$.
Applying Definition 3.14 with the endpoint condition of Lemma 3.12, both diagrams descend to a single box $r$,
so (3.14) fails to be injective. The tail column $ccd$ obtained for the first diagram by the same criterion is also illegal.
Using the whole-segment condition of Counting §10.4(a) and standalone instead excludes only the case where the interior of the first column contains $c$
. The two diagrams descend to $c,r$, respectively, with tail columns $rcd,srd$, respectively.
[DException.lean](../lean/CombUnipotent/MYD/DException.lean) proves the equivalence of the
criteria, the counterexample to the original text, and the two revised combinatorial cycles. The local recoloring in Lemma 3.12 itself remains legal.

**This problem directly affects the original maps in Theorems 2.4(b), 3.16(b) and 5.2 of Construction.**
Fix $G=\mathrm O(5,3)$ and take $\wp=\varnothing$ and the final $\det^0$ for both diagrams.
By (3.15), the two choices after descent still agree. By (3.16) and §6.1, given the groups at both ends and
the descended representation, the normalized lift is determined. The two values of $\varepsilon$ also agree, so the resulting representations are isomorphic.
[PrintedD.lean](../lean/CombUnipotent/Construction/PrintedD.lean)
gives the same conclusion under general row-length conditions and proves that the original label can be recovered from the recursive input upon adopting the whole-segment rule.
Recovering the input from the output representation further requires comparison of associated cycles and Howe duality.
Theorem 2.27 of Counting uses the cardinality of the label set. The correction preserves this set and its signatures and markings,
changing only the recursive map. The collision here is also distinct from the tail signature collision in Lemma 11.10 discussed on page 19 of the review.

[All fibers of the original descent](../lean/CombUnipotent/MYD/EndpointFailure.lean) admit a uniform description.
Among the extended parameters of Construction, fix the type D partition, choice, signature and $\varepsilon$.
Under the original descent rule, each fiber has at most two points. It has exactly two points if and only if it contains a painting that passes the endpoint test
and whose excess segment in the first left column contains $c$. In this case $\varepsilon=0$. Let the first right column have height $b$, and let the $c$ in the excess segment
lie in row $k$, numbered from zero. Changing $(r,c,c)$ in the three boxes $(b,0),(b,1),(k,0)$ of the left diagram to
$(s,r,r)$ gives the other preimage. Once one recovers whether the last box of the first column of the descent target was recolored,
the revised Proposition 3.15(b) gives at most one preimage for each choice.

**Lemma 11.3 follows the published version.** The last item on page 77 already explicitly checks the entire column.
For $\check{\mathcal O}=(3,1)$ of type D, one may take the left column to be $s,r$ from top to bottom, with the right diagram empty.
The last box of its tail is $r$, but its signature is $(2,2)$. The second weight of each box is nonnegative and vanishes only on $r$,
so the equivalence must check the entire column. Having $r$ as the last box still implies $p_t\ge 2$ and
$\varepsilon_\tau=1$. The proof of Proposition 11.8 already treats $q_t=0$ and $q_t>0$ separately.
[Lemma 11.3 and four sets of bounds](../lean/CombUnipotent/MYD/TailCorrection.lean)
and [the check starting from the dual partition](../lean/CombUnipotent/MYD/AlgorithmTail.lean)
cover this example.

The implementation also needs to distinguish the raw weight sum for the difference in column heights from the full tail defined in the paper.
Type B takes one additional boundary symbol according to §11.2, and type D replaces the first excess $r$ with $c$ in the special case.
This completes the implementation. The full tail uses PBP.paperTailSignature and PBP.paperGammaTau.

**Precise revision of Lemma 11.10.** Fix a dual partition of good parity of type B or a nonempty one of type D.
Consider the two comparisons in the original text, namely equal positive truncations with the same $\varepsilon$, or equal nonzero negative truncations.
Let $a=r_1-r_2$. [The classification of truncations](../lean/CombUnipotent/MYD/SharpTailRecovery.lean)
proves that distinct tail signatures require $r_2=r_3=r_4=r_5>0$ and that, up to interchanging the two sides, only the two possibilities in the following table occur.

| Truncation | Common $\varepsilon$ | Left tail signature | Right tail signature | Additional restriction |
|---|---|---|---|---|
| Positive | 1 | $(a+2,0)$ | $(a+1,1)$ | $a\ge 0$ |
| Negative | 0 | $(a+1,1)$ | $(a,2)$ | $a>0$ |

In both cases, the right tail column multiset is obtained from the left one by replacing one occurrence of $r$ with $c$.
Thus under the original comparison hypotheses, **the two tail signatures agree if and only if both tail columns contain $c$ or neither contains $c$**.
This criterion is also equivalent to equality of the two tail column multisets. Positive truncation always recovers the tail signature when $\varepsilon=0$.
For negative truncation one need only exclude $r_1>r_2=r_5>0$.

[The construction of two families](../lean/CombUnipotent/MYD/RepeatedRows.lean) takes, for every $m\ge 0$,
$(y+2m,y,y,y,y)$ of type B, where $y$ is a positive even integer, or $(y+2m,y,y,y,y,1)$ of type D,
where $y$ is a positive odd integer. Each pair of paintings can have the empty choice and the same total signature.
Write $K(t,y)$ for the single term $[(t,0),(0,0),(0,0),(0,0),(y,0)]$ with coefficient one.
In the positive truncation row, both full cycles can be taken equal to $K(2m+1,y)$, with nonzero positive truncation.
When $m>0$, in the negative truncation row, both negative truncations can be taken equal to $K(2m,y)$.
This also includes [the original six-row counterexample](../lean/CombUnipotent/MYD/BalancedCollision.lean).

**Arbitrary suffixes and full cycles.** [The construction for an arbitrary suffix](../lean/CombUnipotent/MYD/RepeatedSuffix.lean)
proves that the row-length restrictions in the table above are also sufficient. In the exceptional case for positive truncation, the two full cycles can always be made equal.
For a given partition of good parity of type B or a nonempty one of type D, two parameters with distinct tail signatures and equal full cycles exist
if and only if $r_2=r_3=r_4=r_5>0$. The exceptional case for negative truncation also requires $r_1>r_2$.
Reattaching any legal prefix before the block of equal rows allows the two parameters to retain the same ordered signature,
the empty choice, and identical full cycles. Thus inductive recovery of the common first marking together with the construction in the reverse direction
gives [the necessary and sufficient condition for injectivity across all signatures in the six types](../lean/docs/blueprints/ac_injectivity.md).
When only one real form is fixed, the signature for which a collision exists need not be the given signature.

The equal-row branch invokes [Lemma 11.9](../lean/CombUnipotent/MYD/Crossing.lean) after double descent,
which requires $r_3>r_5$ in the original diagram. [The version with the row-length condition](../lean/CombUnipotent/MYD/TailRecovery.lean)
follows from this. Lemma 11.13 already assumes quasi-distinguished, so positive $r_2=r_3$ does not occur.
The combinatorial conclusions of Propositions 4.12 and 4.13 remain valid for general inputs.

**The two kinds of parameters in Lemma 11.14.** The painting is taken on the dual orbit, and the row multiplicities of the marked diagram are determined by
$\mathcal O$. The same holds after two descents. In recovering the original choice set, the inner choice and one bit for the first pair
together give a subset of the set of primitive pairs. See [the inverse map of double descent](../lean/CombUnipotent/MYD/BDQuasiImage.lean).

**Descent in (11.37).** For a nonempty $D^*$ dual partition, removing the first column of the left diagram gives a
$C^*$ painting on the tail partition. At the same time the marked diagram loses its first pair $(m-b_0,m-b_0)$, determined solely by the shape.
Thus the two original cycles are equal if and only if the two descended cycles are equal, and the common descended diagram directly gives the signature equality of Proposition 11.19.
See [descent equivalence and cycle equality](../lean/CombUnipotent/CountingProof/QuaternionicDescent.lean).
When the $C^*$ orbit has at most one column, [Lemma 11.2](../lean/CombUnipotent/CountingProof/QuaternionicBase.lean)
also gives a bijection from the first pairs to pairs of nonnegative even integers whose components have fixed sum equal to the size of the orbit partition.

## 3. Counting by signature

**For general parameters one cannot pass directly from a weighted count to an unweighted upper bound.** Write $P=W_\nu$,
$d_\sigma=\dim\sigma^P$, $m_\sigma=[\sigma:\operatorname{Coh}_\Lambda(K(G))]$,
let $A$ denote the labels allowed by the associated variety of the maximal ideal, and let $A^+=\{\sigma\in A:d_\sigma>0\}$. Then

$$
 \sum_{\sigma\in A}m_\sigma d_\sigma
 =\sum_{\sigma\in A^+}m_\sigma+
   \sum_{\sigma\in A^+}m_\sigma(d_\sigma-1).
$$

Definition 3.34 records the support set. After truncation by uppercase $J$, the multiplicities of the constituents are given by Frobenius reciprocity.
Tensoring with the overall sign representation replaces the multiplicity of the sign representation of $P$ with the dimension of the invariant vectors.
Lowercase $j$ determines the special constituent before twisting. After twisting one must also take the special member of the resulting family, as discussed below.
Also write $T$ for the support in Definition 3.34. It suffices to have $T\subseteq A^+$ on the terms with $m_\sigma>0$ to obtain

$$
 \sum_{\sigma\in A}m_\sigma d_\sigma-\sum_{\sigma\in T}m_\sigma
 =\sum_{\sigma\in T}m_\sigma(d_\sigma-1)+
 \sum_{\sigma\in A\setminus T}m_\sigma d_\sigma .
$$

When the weighted sum in Theorem 5.3 equals the number of representations, the original unweighted upper bound holds if and only if
for every $\sigma\in A^+$ with $m_\sigma\ne0$ one has $\sigma\in T$ and $d_\sigma=1$.
If only the weighted upper bound is known, inequality of the two sums alone does not suffice to prove that the original unweighted upper bound fails.
See [summation with truncation by orbit](../lean/CombUnipotent/Continuation/SupportWeight.lean) and
[the necessary and sufficient condition for summation over the original support](../lean/CombUnipotent/Continuation/RetainedWeight.lean).
More generally, let $n_\sigma$ denote the multiplicity after imposing the support condition. By (5.1), the original unweighted upper bound holds if and only if
the sum of the two differences above does not exceed $\sum_{\sigma\in A}(m_\sigma-n_\sigma)d_\sigma$.
This [general criterion](../lean/CombUnipotent/Continuation/CutoffBound.lean) allows the weighted upper bound to be strictly greater than the actual number of representations.

The two examples in the review regard complex groups as real groups and take $(\nu,\nu)$.
Under truncated induction from the sign representation of the parabolic subgroup, the retained constituent and the special constituent belong to the same family. After twisting by the overall sign representation,
they correspond to the same maximal ideal orbit. This gives $T\subseteq A^+$ without invoking the disputed decomposition formula.
Using the comparison of cells in the complex group case and the identification of the maximal ideal orbit, one obtains equality in Theorem 5.3.
Each $\sigma\boxtimes\sigma^\vee$ occurs once in the regular bimodule of coherent continuation,
The weight under $P\times P$ is $d_\sigma^2$. Thus, as soon as one finds a contributing
diagonal term with $d_\sigma=2$, the actual number of representations exceeds the unweighted sum by at least three.

| Group type | Parabolic type | Special constituent before twisting and constituent of multiplicity two in the same family | Unweighted upper bound | Actual number of representations |
|---|---|---|---:|---:|
| $F_4$ | $B_2$ | $\phi_{12,4}$, $\phi_{16,5}$ | 6 | 9 |
| $E_8$ | $A_5+A_1$ | $\phi_{4480,16}$, $\phi_{7168,17}$ | 9 | 12 |

Take $\nu=3(\omega_1+\omega_4)$ and three times the sum of the fundamental weights outside the corresponding parabolic, respectively.
The families and sign multiplicities are taken from [Gyoja–Nishiyama–Shimura, Tables 3 and 6](https://doi.org/10.2969/jmsj/05110001)
and Folz-Donahue et al., [L5 of Table 6](https://arxiv.org/pdf/1810.05556#page=46),
[L28 of Table 9](https://arxiv.org/pdf/1810.05556#page=54).
The [formalization of diagonal weights](../lean/CombUnipotent/Continuation/DiagonalWeight.lean) and
the [computation of diagonal coinduction](../lean/CombUnipotent/Continuation/RegularDiagonal.lean) prove the relations among sign twisting, duality, direct products and squaring.

The review requires only a lower bound. Using also [Geck, Lemmas 3.2 and 3.3 and Corollary 5.6](https://doi.org/10.4171/CMH/273),
one can prove that the lower bound is attained for the two integral parameters above. Let $F_\sigma$ denote the two-sided cell, ordered by inclusion of special orbit closures.
Take any $t\in T$. If $d_\sigma>0$, apply the induction comparison to the constituents before sign twisting and then reverse the order
to obtain $F_t\le F_\sigma$. A cell of highest weight modules has nonzero evaluation on the wall if and only if some term in it has $d_\sigma>0$.
Thus $F_t$ lies below the cell containing the maximal ideal and itself has a nonzero term. The annihilator of this nonzero term is contained in the maximal ideal,
and its associated variety is also contained in that of the maximal ideal. By the strict dimension drop of Borho–Kraft, the two ideals are equal.
Orbit truncation gives $F_\sigma\le F_t$, so $A^+=T$.
See [truncated support](../lean/CombUnipotent/Continuation/IntegralSupport.lean),
[maximal ideals and exact counting](../lean/CombUnipotent/Continuation/IntegralWall.lean) and
[the wall calculation](../lean/CombUnipotent/Continuation/OnTheWall.lean). The geometric and cell comparison theorems, the identification of the regular bimodule for complex groups and the table entries are taken from the literature.

**A separate error was also found.** Set $W_0=W(\Lambda)$ and let

$$
x=j_P^{W_0}\operatorname{sgn}_P,\qquad
t=x\otimes\operatorname{sgn}_{W_0},\qquad
s=\operatorname{sp}(t).
$$

$s$ be the unique special member of the family containing $t$. The last equality in Proposition 3.33 should read
$\sigma_{\nu,I_\nu}=s$. In the criterion for $I=I_\nu$ in Lemma 3.35, the right-hand side must use
$\sigma_{\nu,I}=s$. Necessity follows from the corrected 3.33. Sufficiency also requires the addition of the
Borho–Kraft strict dimension drop pointed out in the review. In addition to $\tau_\Psi\cap P=\varnothing$, Proposition 5.5 should require
$\sigma_\Psi=s$. The duality in Proposition 3.38 acts on the entire family and can be retained.

| $W_0$ | $P$ | $x$ | Original $t$ | Corrected $s$ |
|---|---|---|---|---|
| $E_7$ | $A_4+A_1$ | $\phi_{512,11}$ | $\phi_{512,12}$ | $\phi_{512,11}$ |
| $E_8$ | $A_4+A_1$ | $\phi_{4096,11}$ | $\phi_{4096,27}$ | $\phi_{4096,26}$ |

Each row has two constituents, both of multiplicity one. This error was identified by comparing the [classification of sign twists](https://arxiv.org/pdf/2104.10821#page=2)
with [FJMN, Table 8](https://arxiv.org/pdf/1810.05556#page=48),
[Table 9](https://arxiv.org/pdf/1810.05556#page=51).
For general dominant parameters one also has $A^+=T$. The number of nonzero highest weight basis elements on the highest weight module side differs only by an additional factor of
$[W:W_0]$. By Hotta's formula, the orbit dimension of a family $F$ is $2(|\Phi^+|-a(F))$,
which is nondecreasing along Geck's order. Comparing dimensions alone suffices to carry over the strict dimension drop argument.
See the [corrected criterion](../lean/CombUnipotent/Continuation/SpecialWall.lean)
and [conditions for failure](../lean/CombUnipotent/Continuation/SignObstruction.lean).

**Effects of the two errors on special unipotent parameters.** For each irreducible factor of the integral root system, examine the parabolic columns for every nonsingleton family. Multiplicity greater than one occurs in uppercase $J$
precisely for the two pairs in the first table, and lowercase $j$ loses specialness after sign twisting precisely for the two pairs in the second table.
At $\nu=\check h/2$, the even-degree part of the dual Lie algebra contains the entire triple and has Weyl group $W_0$.
Projection onto each factor gives an even orbit or the zero orbit, and the zero subsystem gives $P$. Comparison with the even weighted diagrams rules out the four pairs above.
This also covers $\nu$ that are nonintegral in the original root system. The equality condition in Theorem 5.3 still requires independent verification.
The tables above and the orbit classification are inputs from the literature.

For the six types, [under the matching conditions between classical type labels and orbit truncation](../lean/CombUnipotent/Continuation/Matching.lean),
multiplicity one follows independently. The exceptional type counterexamples require no changes to the program that counts using these labels.

**Type D at $\nu=\check h/2$.** The [wall calculation](BMSZ_counting_D.pdf#page=3) proves JEMS (3.14), v4 (3.24),
for $\sigma\in\operatorname{Irr}_{\overline{\mathcal O_\nu}}(W(\Lambda))$ without assuming (3.13).
Among labels with a nonzero fixed space the orbit bound selects those with maximal Lusztig $a$-value.
Each selected ordered pair has a unique Pieri chain. On the integral block the first column excludes the reverse order.
On the half-integral block the two constituents of the equal pair share a total fixed dimension of one.

**The translation condition on page 32 of Counting.** Once $\mathfrak b'$ is fixed, the difference of the differentials is
$$
d\Gamma_{\nu+\beta}-d\Gamma_\nu
=\xi_{\mathfrak b'}(w(\nu+\beta)-\rho)-\xi_{\mathfrak b'}(w\nu-\rho)
=\xi_{\mathfrak b'}(w\beta).
$$
Differentiating the first condition as printed would give $\xi_{\mathfrak b'}(\beta)$ on the right-hand side,
forcing $w$ to fix every element of $Q$. In Definition 4.2, $\xi$ varies with the parameter, so there is no need to insert $w$.
See [necessity, existence and uniqueness of translation](../lean/CombUnipotent/Cartans/RealParameterBorelWeight.lean) and
the [rank-one counterexample](../lean/CombUnipotent/Cartans/RealParameterBorelOrbit.lean).

**Two odd-rank cases.** On a string of length $d$, the coordinates of $2\lambda$ are $d-1-2j$.
For $\widetilde A$ of odd rank, rows of bad parity have odd length, so $\Lambda_b$ is integral and
$\Lambda_g$ is half-integral. In this case $n_g$ is even and $n_b$ is odd, and (6.17) already excludes this branch.
For $(2,1)$ of $\mathrm{GL}_3(\mathbb R)$, the row $(2)$ of bad parity would become a row of good parity if reassessed
at rank two. It suffices to retain the terminology from the original rank. The two factors in Proposition 7.1 use the same formula.
See [WeightCoset.lean](../lean/CombUnipotent/CountingProof/WeightCoset.lean).

**Numerical relevance in type A.** Real general linear groups of odd rank with a nonempty bad parity block are precisely the cases in which reclassifying the bad parity block at its own rank
changes the parity of the lengths of the rows designated as bad. For the unitary type, let $B$ be the size of the bad parity block.
(6.17)–(6.18) require only that $B$ be even and $B\le2\min(p,q)$.
(2.6) additionally requires each bad parity row length to occur an even number of times. Once this condition holds, the remaining signature is uniquely determined
as $(p-B/2,q-B/2)$. A positive count also requires this signature to lie in the support of the good parity part.
A numerically relevant signature exists and the count is zero for every signature if and only if $B$ is even and some bad parity row length has odd multiplicity.
See [labels, relevance and support](../lean/blueprint/src/chapters/type_a.tex).

**Cartan parameters in type B.** Take $\mathrm{SO}(3,2)$ and $\check{\mathcal O}=(1^4)$.
Here $n_b=2$, and the original text allows $t=a=c=d=0$, which would give $t_1=1,t_2=-1$.
Adding $n_b-c-d\le 2t$ is precisely what ensures that both exponents are nonnegative. Conversely, the original parameters are recovered from
$t=t_1+t_2$ and $a=c+d+a_g$, see
[CartanB.lean](../lean/CombUnipotent/CountingProof/CartanB.lean).

**The inducing subgroup in type D in Proposition 8.2 on page 53 (JEMS p. 73).**
The determinant imposes one condition across all blocks. The [proof for arbitrary rank](BMSZ_counting_D.pdf)
([TeX](BMSZ_counting_D.tex)) derives the stabilizer and its character from Definition 4.2 and Theorem 4.5,
including the two orientations when the inducing subgroup lies in the even subgroup.
The [signature calculation](BMSZ_counting_D.pdf#page=6) then gives Proposition 8.6, Corollary 8.7 and
the original type $D$ formula of Theorem 2.27.

In the good parity part of the proposition, write $n=n_g$, let $(p_g,q_g)$ be the remaining signature and take the full determinant-one group
$\mathrm{SO}(p_g,q_g)$. In type D one has $\Lambda_g=\mathbb Z^n$ and $W_g=W'_n$.
Replace $W'_c$ by $W_c$ in the D row and retain the final restriction to $W'_n$. The revised terms are

$$
\left.\operatorname{Ind}_{H_t\times W_s\times W_r\times W_c\times W_d}^{W_n}
\left(\eta\boxtimes\overline{\mathrm{sgn}}\boxtimes
\overline{\mathrm{sgn}}\boxtimes 1\boxtimes 1\right)\right|_{W'_n},
\qquad
\begin{aligned}
 2t+c+d+2r&=p_g,\\
 2t+c+d+2s&=q_g .
\end{aligned}
$$

Here $\eta$ is given in (8.2), and $\overline{\mathrm{sgn}}$ is the permutation sign in (7.4).
$W'_n$ is the subgroup in which the product of the coordinate signs is $1$. First consider the actual stabilizer required by Theorem 4.5.

Take $t$ complex pairs, $s$ negative definite and $r$ positive definite compact planes, together with $a=c+d$ split coordinates.
In a complex hyperbolic basis, each weight line $x$ is paired with the opposite weight line $\iota x$.
The permutation $b$ induced by real conjugation exchanges the two coordinates and reverses both weights on each complex pair, reverses the weight on each compact coordinate,
and fixes the weight lines on the split coordinates. Real conjugation carries an additional minus sign on negative definite compact planes.
The [real diagonal group](../lean/CombUnipotent/Specht/CartanCoordinatesTorus.lean)
is given by $z_xz_{\iota x}=1$, $z_{b x}=\overline{z_x}$ and is denoted by $T$.
It separates all weight lines, so every normalizing matrix must be monomial. Preservation of the pairing forces its support permutation to come from a signed permutation.
If positive and negative compact planes were exchanged, the [real structure condition](../lean/CombUnipotent/Specht/CartanCoordinatesConjugation.lean)
would force $|z_x|^2=-1$. Permutations of the pairs contribute a square to the determinant, and reciprocal multipliers cancel,
leaving only sign changes within each pair. Thus the [normalizer quotient](../lean/CombUnipotent/Specht/CartanCoordinatesQuotient.lean) is

$$
N(T)/T\simeq W'_n\cap(H_t\times W_s\times W_r\times W_a).
$$

Applying this matrix computation to the original text uses the conjugacy classification of real Cartan subgroups and
$T\simeq(\mathbb C^\times)^t\times\mathrm{SO}(2)^{s+r}\times(\mathbb R^\times)^a$
the topological description of the above group. Fix $\xi$. At $\nu=0$, Definition 4.2 prescribes $d\Gamma_0=\delta(\xi)$.
In (4.2), the half-sum of the positive roots of $D_{s+r}$ and the sum of the positive compact imaginary roots have integral coordinates.
Here the corresponding root sets are empty when $s+r<2$. The half-roots $\pm(e_i+e_j)/2$ on the complex pairs are also integral weights on the corresponding compact circles.
Thus $\Gamma_0$ is unique on the identity component, and the remaining choices are the characters of $\{\pm1\}^a$.
The imaginary root shift in (4.5) is trivial on the split sign matrices.
[Matrix conjugation](../lean/CombUnipotent/Specht/CartanCoordinatesAction.lean)
acts on the signs only by coordinate permutations, and every permutation is realized.
The [character orbit](../lean/CombUnipotent/Specht/SplitCharacters.lean) is uniquely determined by the size $d$ of the chosen subset.
In coordinates adapted to this orientation, the [stabilizer](../lean/CombUnipotent/Specht/CartanStabilizerD.lean) is

$$
W_\gamma=W'_n\cap(H_t\times W_s\times W_r\times W_c\times W_d).
$$

The condition that the number of sign changes be even is imposed only once. If there is an unpaired coordinate, the full inducing subgroup contains an element with an odd number of sign changes,
so induction followed by restriction equals direct induction from the intersection above. If all coordinates at positive rank form complex pairs, restriction retains
the contributions of [both conjugate embeddings](../lean/CombUnipotent/Specht/CartanRestrictionD.lean).
Write $K$ and $\chi$ for the corrected inducing subgroup and character above.
For $c>0$ the printed subgroup is $\ker(\epsilon_c|_K)$, where $\epsilon_c$ is the product of the signs on the $c$ coordinates.
By induction in stages the printed term contains the corrected term plus
$\left.\operatorname{Ind}_K^{W_n}(\chi\epsilon_c)\right|_{W'_n}$.
The [equivariant maps](../lean/CombUnipotent/Specht/CartanModuleD.lean) give the decomposition before and after restriction.
For $c>0$ the map on generators is $[g,z]\mapsto([g,z]_\chi,[g,z]_{\chi\epsilon_c})$.
For $a\in K$ with $\epsilon_c(a)=-1$, its inverse sends $([g,x]_\chi,[g,y]_{\chi\epsilon_c})$ to
$[g,(x+y)/2]+[ag,\chi(a)(x-y)/2]$. At $c=0$ the two inductions coincide.
The [multiplicity comparison](../lean/CombUnipotent/Specht/CartanDiscrepancyD.lean) applies to every finite-dimensional complex $W'_n$-module.
For $c>0$, the restriction of $\epsilon_c$ to the actual stabilizer is trivial exactly when $s+r+d=0$.
In that case the printed term counts the entire corrected summand twice.
Twisting by $\epsilon_c$ moves the horizontal $c$-strip to the right diagram. The [criterion for each signature](BMSZ_counting_D.pdf#page=8)
determines exactly when this extra term contributes to the count after summing over the Cartans and the retained labels.

For the maximally split Cartan, the orbit sizes are $\binom nc$, totaling $2^n$.
The printed formula doubles the dimension of each term with $c>0$, so the [sum of the dimensions](../lean/CombUnipotent/Specht/SplitDimension.lean)
becomes $2^{n+1}-1$.

**Discrepancy in the trivial multiplicity.** The dual orbit $(1^{2n})$ has $\lambda=0$. By (7.1),
the stabilizer is the entire $W'_n$, and the two signs cancel, so (7.2) takes only the trivial multiplicity.
When $n>0$, the [imaginary root sign](../lean/CombUnipotent/Specht/CartanSignD.lean)
is negative on the simultaneous sign change of both coordinates in each complex pair, so no orientation contributes when $t>0$.
On the compact planes, the product of the orientation signs of the two roots $e_i\pm e_j$ is negative precisely when the permutation inverts the pair.
By Frobenius reciprocity, each orbit contributes one copy of the trivial representation if and only if $t=0$ and $s,r\le1$.
For $(n,n)$ one has $s=r$, and the two branches give $n+1$ and $n-1$ terms respectively, totaling $2n$.

A [term-by-term comparison](../lean/CombUnipotent/Specht/OrthogonalTerm.lean) shows that the printed formula gives excess trivial multiplicity
precisely when $t=s=r=d=0$, that is, $c=n$. In this case the actual stabilizer is already the entire $W'_n$.
The printed formula induces the trivial representation from $W'_n$ to $W_n$ and then restricts it back to $W'_n$, yielding two copies of the trivial representation.
Thus the [original formula and the direct orbit sum](../lean/CombUnipotent/Specht/CartanMultiplicityD.lean) give $2n+1$ and $2n$, respectively.

Independently, the [signature recurrence](../lean/CombUnipotent/CountingProof/SplitZero.lean) gives the actual paintings the
signature polynomial $n(xy)^{n-1}(x+y)^2$. The coefficients at $(n,n)$ of the three classes of tail terms are $1,n,n-1$, respectively.
Lean has verified the matrix normalizer for the given real structure, the action on split signs and the finite group multiplicity computations above.
The [paper proof](BMSZ_counting_D.pdf) uses the real Cartan classification, the topological component group,
the identification of parameters in Definition 4.2, Theorem 4.5 and the wall comparison.
Their full identification with the coherent continuation and representation count in Lean remains open in
[#14](https://github.com/jiajunma/unipotentrepn/issues/14).

**The two constituents of an equal bipartition.** For $|\sigma|=r>0$, the type I constituent on page 55 is
$j_{S_{2r}}^{W'_{2r}}(2\sigma)$, where $2\sigma$ repeats each row. Under the conjugated embedding below the
$\eta$-line selects this same constituent. See [the note on the two inductions](BMSZ_review_decisions.pdf#page=1).
Fix its invariant symmetric form, interchange the two halves in the bipartition model, and take the transpose.
The paired sign changes in (8.2) imply that a vector of type $\eta$ is nonzero only when exactly one coordinate is chosen from each pair.
Evaluation at the standard coordinates identifies this space with $\operatorname{End}_{S_r}(\sigma)$,
so it is one-dimensional, and the interchange involution acts positively on it. A single sign change interchanges the two constituents.
[WeylComponents.lean](../lean/CombUnipotent/CountingProof/WeylComponents.lean)
proves that both are irreducible, and [WeylDiagonal.lean](../lean/CombUnipotent/CountingProof/WeylDiagonal.lean)
proves that their multiplicities in $\operatorname{Ind}_{H_r}^{W'_{2r}}\eta$ are 1 and 0, respectively.

**The coordinates determine which branch is called I.** The preceding paragraph first computes using the standard embedding in (8.1). Calling the constituent containing
$\eta$ I solely on the basis of this embedding would conflict with (8.4). In the example $(2,2)$ of type $D_2$,
the stabilizer of $\lambda=(1/2,1/2)$ is generated by the ordinary transposition, on which $\eta$ is positive,
but (8.4) gives II. See [RankTwoTest.lean](../lean/CombUnipotent/CountingProof/RankTwoTest.lean).

In the compatible bases of (6.5)–(6.7), the reality condition on the quaternionic paired part is
$a_{2i}=\overline{a_{2i-1}}$, and the imaginary roots are $e_{2i-1}-e_{2i}$.
Hence the sign in (4.6) is negative on ordinary transpositions and positive on negative transpositions. Let
$v=(1,-1)^r$. Keeping the abstract character (8.2) and changing the embedding to $h\mapsto vhv^{-1}$
gives this character. See [CartanReal.lean](../lean/CombUnipotent/CountingProof/CartanReal.lean)
and [CartanCharacter.lean](../lean/CombUnipotent/CountingProof/CartanCharacter.lean).
Upon induction to the full group $W$, this is inner conjugation and leaves the formula unchanged.

With respect to the interchange involution for the standard embedding, the eigenvalue of I is now $(-1)^r$.
On the other hand, the two signs in the definition of the left cell cancel on the stabilizer, and the stabilizer of an all-positive weight fixes
exactly one line in $(\sigma,\sigma)$ on which interchange acts positively. Each negative coordinate reverses the interchange sign once,
so the two agree if and only if the number of negative coordinates has the same parity as $r$. This gives the original (8.4)
and also (8.5) for nonnegative coordinates. See
[DoubleBranch.lean](../lean/CombUnipotent/Specht/DoubleBranch.lean)
and [CartanBranch.lean](../lean/CombUnipotent/CountingProof/CartanBranch.lean).

**The bad parity part.** For $(1,1)$ of type $B$, the left diagram has a single box and the right diagram is empty.
Under the three conditions of Definition 8.5 alone, the left box can contain $\bullet,c,d$, giving three possibilities.
Requiring the dots in the two diagrams to coincide leaves $c,d$, in agreement with the two paintings for $\mathrm{GL}_1(\mathbb R)$.
[BadExample.lean](../lean/CombUnipotent/CountingProof/BadExample.lean) verifies the three cardinalities.
In general, let $v$ be the height of the left column after removing $d$ plus the height of the right column. The number of common dots in this column is
$\lfloor v/2\rfloor$. This also gives the inverse map in Lemma 9.2, see
[BadPair.lean](../lean/CombUnipotent/CountingProof/BadPair.lean)
and [BadGL.lean](../lean/CombUnipotent/CountingProof/BadGL.lean).

**The full discrepancy in Definition 8.5.** For the bad part of (8.6)–(8.7), write $b(\lambda)$ for the corresponding number of GL paintings,
and $R$ for the number of independent paintings of the two diagrams satisfying only the three printed conditions.
$R=b(\lambda)$ if and only if the bad part is empty or the type is $C^*,D^*$.
Every nonempty bad part of ordinary type gives a strict overcount. For $C,D$ we have $R=b(\lambda)^2$.
For $B,M$, write $L$ for the left half-diagram and $\mathcal S(L)$ for the set of all subdiagrams obtained by deleting at most one box from each column,
including $L$ itself. Then

$$
 R=\sum_{\nu\in\mathcal S(L)}\#\mathcal S(\nu).
$$

See [the exact discrepancy](../lean/CombUnipotent/CountingProof/RawCountExact.lean).
In (8.15) one must also specify the real form and count the good part. Fix an admissible ordered signature and the relevant branch.
Omitting the condition that the dotted boxes coincide gives a strict overcount if and only if the signature contributes, the bad part is nonempty,
and the type is one of $B,C,D,M$. If the good part gives zero at this signature, both sides vanish.
[The discrepancy for each signature](../lean/CombUnipotent/CountingProof/PaperOvercount.lean)
shows that the ratio of the original count to the corrected count is exactly $R/b(\lambda)$ whenever the denominator is nonzero.

**Proof of Proposition 9.3, pages 61–62.** Retain the proposition and the orbit bound, and delete the opening assertion that “the wave front cycle has only one orbit.”
For example, for $\check{\mathcal O}_b=(1,1)$ of type $\widetilde C$, induction from a genuine character of the rank-one linear factor to
$\mathrm{Mp}_2(\mathbb R)$ gives coefficient 1 for each of the two regular real orbits.
Induction from $\mathrm{GL}_1(\mathbb H)$ to the quaternionic factor $\mathrm{SO}^*(4)$ also gives two terms.
This can be seen by taking the empty source diagram and $\kappa=1,2$, respectively, in JAMS (9.37).
[The signed diagram computation](../lean/CombUnipotent/Theory/InductionTwoOrbits.lean)
and [real matrix conjugacy classes](../lean/CombUnipotent/Theory/InductionTwoClasses.lean)
give the finite computation and the conclusion after applying the wave front induction formula, respectively.

It suffices to move the count in the original proof forward. The infinitesimal character and the orbit bound still place all irreducible subquotients in the target packet.
In the real linear case, use the family of exterior powers from the paper in the compact picture for the block parabolic. Diagonal sign changes require an exterior power basis vector to contain exactly
all the coordinates of the sign blocks and none from the remaining blocks. Each block acts on this line by the required determinant character,
so the sum of the multiplicities of all test types is 1. In the metaplectic case, retain the same genuine half-determinant character on both sides,
and replacing exterior powers by conjugate exterior powers gives the same computation on the real orthogonal blocks. In the quaternionic case, take only the trivial compact type.

For each induced representation, first choose an irreducible subquotient containing a test type. By the Vogan parameters in the minimal principal series,
distinct linear inputs select distinct subquotients, and there is only one input in the quaternionic case. By the count in Corollary 8.7 and Lemma 9.2,
these subquotients already exhaust the target packet. Thus every representation in the packet contains a test type.
By additivity of compact type multiplicities, the composition length of each induced representation is at most 1 and is nonzero.

Lean constructs the quotient map from [sections for induction in stages](../lean/CombUnipotent/Theory/SectionSplitData.lean).
The same set of sections gives [compact group models for the principal series and the quotient](../lean/CombUnipotent/Theory/FineStage.lean).
When transferring the orbit bound from the full group to the special group, one must explain how to extract the required branch. When there is only one coset, use the
[restriction isomorphism](../lean/CombUnipotent/Theory/PrincipalDirect.lean). If there are two maximal flag orbits,
use [the two opposite eigenvalues of the Pfaffian central element](../lean/CombUnipotent/Theory/PrincipalHalf.lean)
to separate the two terms. Taking the coefficient at each coordinate outside the packet gives [the required support conclusion](../lean/CombUnipotent/Theory/PrincipalSupport.lean).
Given these models, the corresponding standard module formulas, and the identification of Vogan parameters,
[Proposition 9.3](../lean/CombUnipotent/Theory/PrincipalChoice.lean) gives the actual irreducible representations and the bijection.
This discussion lists the comparisons used in the proof. The main text of the erratum need only replace the single-orbit argument.

In the finite model of Proposition 9.3, assign to a GL block of length $n$ and sign $\epsilon$ the string
$(\epsilon,n-1-2j)$, $0\le j<n$.
Counting by sign and absolute value and subtracting counts at arguments differing by 2 recovers the multiplicity of each block length.
This gives [the injection on signed permutation orbits](../lean/CombUnipotent/CountingProof/BlockSignsOrbit.lean)
and [the cardinality argument for the reduction](../lean/CombUnipotent/CountingProof/BlockSignsInduction.lean).
Using [characters of the actual split Cartan](../lean/CombUnipotent/Theory/SplitVogan.lean),
one need only check the values of a single coordinate at $-1$ and $e^2$ to recover the sign and exponent.
[Identification in the principal series](../lean/CombUnipotent/Theory/FineVogan.lean) uses the registered separation theorem for principal series with a common
fine subquotient. One must take Weyl orbits of the two kinds of data simultaneously.
In [the example $(4,4,2,2,2,2)$ of type $D$](../lean/CombUnipotent/Theory/FineVoganCollision.lean),
two distinct paintings have the same compact type and the same permutation orbit of exponents.

**Proposition 8.6, type $D^*$.** Keep $\widetilde\tau_b=(\mathcal O'_b,\mathcal O'_b)$ on page 59
([JEMS p. 80, marked p. 82](BMSZ_review_decisions.pdf#page=1)). The complex diagram in v4 (2.11) has $n_b$ boxes.
Its columns are even, so its rows occur in equal pairs. Counting one row from each pair in each entry
gives exactly $\tau_{L,b}=\tau_{R,b}$ in v4 (8.6)–(8.7), with $n_b/2$ boxes in each entry.
In [WeylRanks.lean](../lean/CombUnipotent/CountingProof/WeylRanks.lean), `label_Dstar` computes these entries as `shapes μ`, where `μ` is the full complex diagram.

In the definition of $C_b$ on the same page, one must induce directly to $W'_{n_b}$. If one first induces to $W_{n_b}$ and then restricts,
the sign-change character is identically 1 on the inducing subgroup because $H_{n_b/2}\subset W'_{n_b}$.
When $n_b>0$, the full restriction of the diagonal representation then changes the multiplicity from 1 to 2.
See [EvenInduction.lean](../lean/CombUnipotent/Specht/EvenInduction.lean).

**Column indices in the proof of Proposition 10.1.** On page 64 after (10.1), (10.2), the dots in column $i$ are counted twice using $j$ as the variable. Under the coordinate convention of (2.3),
both occurrences of $(i,j)$, $P(i,j)$, $Q(i,j)$ must be changed to $(j,i)$, $P(j,i)$, $Q(j,i)$.
In $C^*$ the left column consists entirely of dots, so $c_i(\iota_\wp)$ equals the number of dots in that column.
In $D^*$, $c_{i+1}(\iota_\wp)$ still gives a lower bound for the number of dots in column $i$.
In both types the right diagram has the same set of dots as the left diagram, so this number is at most $c_i(\jmath_\wp)$.
The conclusion of the proposition remains unchanged. See [the box-by-box conditions on columns](../lean/CombUnipotent/CountingProof/QuaternionicPaperColumns.lean)
and [nonemptiness forces the selection to be empty](../lean/CombUnipotent/CountingProof/QuaternionicPaperInput.lean).

**(10.5)–(10.6) in type M.** The original text first applies the inverse shape shift and then performs naive descent. When using the original columns directly,
if $(1,2)$ is unselected, check whether the first column of $P$ contains $c$, and if it is selected, check whether the first column of $Q$ contains $d$.
Take $B^-$ if the corresponding condition holds and $B^+$ otherwise.
When the first pair is selected, if both the shape and the box colors undergo descent using the diagrams after the inverse shape shift, while the label alone is still checked against the original $P$,
then exactly half the paintings for a fixed selection are mislabeled, and this mixed rule also loses injectivity.
If the inverse shape shift is skipped entirely, [naive descent](../lean/CombUnipotent/CountingProof/CMDescent.lean)
remains injective for a fixed shape, but [the first right column of the output](../lean/CombUnipotent/MYD/LegacySelectionCM.lean) has $(r_1-r_2)/2$ extra boxes.
[Label pairing](../lean/CombUnipotent/CountingProof/SelectedTagPairs.lean)
gives the conditions in both directions. No change to the formula is needed when read in the order of composition in (10.6).

**The good parity part.**

Let $r_i=r_i(\check{\mathcal O})$, $k=(r_1-r_2)/2+1$.
The diagonal shift in Proposition 10.9 corresponds to $(xy)^z$. Removing the first two rows changes the total degree by $r_1+r_2$.
The tail polynomial has total degree $2k$. Hence $2z+2k=r_1+r_2$ uniquely gives $z=r_2-1$.
Since $c_1(\mathcal O)=r_1+1$ in this range, the common exponent is $c_1(\mathcal O)-2k$.
In the proof of Proposition 10.2 the two $\mathrm{PBP}_\star$ subscripts stand.
See [the passage from the polynomial to a fixed group](BMSZ_review_decisions.pdf#page=3).
This exponent agrees with $2c_1(Q)$ in type D and $2c_1(P)-1$ in type B in the two descents,
where $P,Q$ denote the two diagrams of the special shape. The printed formulas (a) and (b) use
$c_1(\check{\mathcal O})$ and $c_1(\check{\mathcal O})-1$, respectively.

[The coefficientwise formula](../lean/CombUnipotent/CountingProof/PrintedRecurrence.lean)
uses the original criterion $(2,3)\in\mathrm{PP}_\star(\check{\mathcal O})$.
When only two rows remain in type D, the difference between the second row and the appended zero row is odd, so this pair does not belong to the set of primitive pairs.
In this case the inner triple is $(1,0,0)$, and both branches give the same shifted tail polynomial.
Take $e=0$ for an unrestricted tail column and $e=1$ for a restricted tail column. The first exponents of the three classes $d,\{r,c\},s$
range over the integers in $[1,2k-1-e]$, $[1,2k-e]$, $\{0\}$, respectively, each occurring once.
Subtract $(z+i,z+2k-i)$ from the desired signature and sum the resulting inner coefficients, with negative coordinates contributing zero.

[Uniqueness of the shift exponent](../lean/CombUnipotent/CountingProof/ShiftRigidity.lean)
applies to every admissible selection and to any tail class or the sum of all three classes. Let $N$ be the total dimension of the signature.
The polynomials of all three classes are nonzero. Upon replacing the exponent by $z$, the total degree of the support is
$N+2(z-(r_2-1))$. Thus whenever the exponent is incorrect, all coefficients of total degree $N$ vanish,
while the value at $(1,1)$ always remains unchanged. Let $m=c_1(\check{\mathcal O})$ be the number of positive rows.
The printed formula is correct for all signatures if and only if $r_2=m+1$ in the primitive pair branch or $r_2=m$ in the other branch.
In type D, $m$ is even and $r_2$ is odd, so the latter equality is impossible.

[OrthogonalSignatures.lean](../lean/CombUnipotent/CountingProof/OrthogonalSignatures.lean)
further proves the coefficientwise equality for the empty selection for every dual orbit of good parity in types B and D.
Once the tail class is fixed, the tail signature uniquely determines the entire column. Two descents give an injection into the candidate pairs,
and equality of the total counts makes the injections on all three tail classes simultaneously surjective, thus preserving the multiplicity of every monomial.
[SwapB.lean](../lean/CombUnipotent/CountingProof/SwapB.lean) gives bijections for arbitrary selections
that preserve each of the two B labels and the signature. [SelectedB.lean](../lean/CombUnipotent/CountingProof/SelectedB.lean)
extends the polynomial equalities for the three classes in type B to all selections.
[SelectedRecurrence.lean](../lean/CombUnipotent/CountingProof/SelectedRecurrence.lean)
and [SelectedCM.lean](../lean/CombUnipotent/CountingProof/SelectedCM.lean)
further prove Propositions 10.11 and 10.12 for arbitrary admissible selections, with the right-hand sides of the equalities using the selections obtained from the original selection by two or one
descents, respectively. Column interchange in type D preserves the entire tail column and the criterion for the equal-row exception.

**The exponent after full expansion.** The single-step shift is unique, but discrepancies at different levels may cancel.
Let $m$ be the number of positive rows and $h=\lfloor m/2\rfloor$. Iterating the printed formula of Proposition 10.11 all the way to the bottom
gives the correct values for all coefficients if and only if

$$
 \sum_{j=1}^h r_{2j}=h(m-h+1)+\#\mathrm{PP}_\star(\check{\mathcal O}).
$$

See [the iteration criterion](../lean/blueprint/src/chapters/selected_descent.tex).
This equality checks only the final result and cannot replace $r_2-1$ at each step.

**Nonvanishing criterion for a given ordered signature.** First check that the partition and the real form themselves are admissible.
Let $g$ be the good part and $m_b$ half the size of the bad part. All $r_i$ below are taken from $g$.
Define

$$
 L(g)=\sum_{j\ge1}r_{2j}-\#\mathrm{PP}_\star(g)-
       \mathbf 1_{\{\star=D,\ g\ne\varnothing\}},\qquad
 L_*(g)=\sum_{1\le j\le\lfloor\ell(g)/2\rfloor}(r_{2j}+1).
$$

We say that all complete pairs are strict if $r_{2j-1}>r_{2j}$ for every $2j\le\ell(g)$.
Let $g'$ denote the good part with its first row removed, with $g'$ still empty for the empty diagram. The following table lists necessary and sufficient conditions for the total count to be positive.

| Type | Condition |
|---|---|
| $B,D$ | $\min(p,q)\ge m_b+L(g)$ |
| $C,M$ | All admissible inputs |
| $C^*$ | All complete pairs of $g$ are strict, and $\min(p,q)\ge m_b+L_*(g)$ |
| $D^*$ | All complete pairs of $g'$ are strict. If the original partition is nonempty and $g$ is empty, branch I is also required |

See [signature intervals for the ordinary orthogonal types](../lean/blueprint/src/chapters/selected_descent.tex)
and [the criterion for the six mixed types](../lean/blueprint/src/chapters/selected_descent.tex).

## 4. Orbit induction

**From matrices to orbit labels.** The two matrices on page 60 give, respectively,
$X=H+i(E+F)$ and $iE$. A [compatible homomorphism](../lean/CombUnipotent/Cayley/Compatible.lean)
satisfies the commutative diagrams for both complex conjugation and negative transpose.
[Existence](../lean/CombUnipotent/Cayley/Realize.lean) and
[uniqueness up to compact group conjugacy](../lean/CombUnipotent/Cayley/Labels.lean)
give the [Kostant–Sekiguchi bijection](../lean/CombUnipotent/Cayley/Correspondence.lean).
Within a [fixed complex orbit](../lean/CombUnipotent/Cayley/Fixed.lean), the indices of the primitive forms of $E$
equal the multiplicities of the graded kernel quotients of $X$ row by row. Thus both sides can be computed using the same signed Young diagram.

The signed truncation in (9.29) on page 66 should be defined directly. In type B, the first-row labels $(1,0)$ and $(-1,0)$ become identical upon forgetting the labels,
but the labeled $\Lambda_{(1,0)}$ retains only the former. Thus the general descent asserted in the original text does not hold.
In Proposition 10.5(b), first perform the labeled lift separately on the original term and the determinant-twisted term, then forget the labels and add.
Each nonzero coordinate is positive in exactly one of the two lifts, yielding precisely the two allowed signed box-removal terms.
See [truncation and determinant twist](../lean/CombUnipotent/Orbit/Truncation.lean) for details.

According to (9.34) on page 67 of JAMS,
$\kappa\ge c_2(\mathcal O')$. After adding two boxes to each of the first $\kappa$ rows, take the partition
maximal in dominance order subject to the parity conditions of the complex Lie algebra. Thus the orthogonal branch consists of $B,D,D^*$ and the symplectic branch of $C,\widetilde C,C^*$.
For $D^*$ every even part has even multiplicity. The even total size gives an even number of odd parts, so $c_1(\mathcal O')$ is even.
Since $\kappa$ is also even, the two formulas agree for every complex input of type $D^*$. Its printed position may therefore stand.
For example, if the complex orbit of type $C^*$ has row lengths $[2]$, taking $\kappa=2$ directly gives $[4,2]$, which already satisfies the symplectic condition.
The original grouping gives $[4,1,1]$. This input has no signed diagram of type $C^*$. Whenever a signed diagram of quaternionic type exists,
both $c_1(\mathcal O')$ and $\kappa$ are even, and the two groupings give the same column lengths. The [note on Lemma 10.3](BMSZ_JAMS_10_3.pdf) derives $\delta_0=\mathcal O(1)$ for good quaternionic descents and explains the uses in Theorems 10.2 and 10.9.

In the odd branch with $\delta_0<0$ in (9.37), put $t=(1-\delta_0)/2$.
Truncation still removes $(t,t)$. Since $c_2-c_3=2$ and $c_1-c_2=2(t-1)$, the successive increments are
$(1,1)$ and $(t-1,t-1)$, with multiplicity 2 taken from Appendix A.7(b). For example, for the zero orbit of type $C$
$[1,1]$ with $\kappa=1$, the original formula gives signature $(3,3)$ and the corrected formula gives $(2,2)$.
The good descent of §10.1 always satisfies $\kappa\ge c_1(\mathcal O')$ for the types in (9.37),
so the main induction never passes through this branch.

In Appendix A.2, write $u=\dim\ker X_0$ and $\kappa=\dim E$.
If $\kappa\ge u$, then $S^*|_{\ker X_0}$ is injective, so $V_S=0$.
If $\kappa<u$, its kernel intersects $R_0$ trivially and still has dimension $u-\kappa$ after projection.
Thus it suffices to take the positive part. [Ranks of block matrices](../lean/CombUnipotent/Orbit/ParabolicRank.lean)
further computes the three corrected columns of §9.6 and all subsequent columns directly from the two classes of representatives in (A.8) and (A.11).

[Complex orbit computation](../lean/CombUnipotent/Orbit/Induction.lean) proves the characterization by dominance order,
and [Lemma 10.3](../lean/CombUnipotent/Orbit/Doubling.lean) proves that descent recovers the original diagram.
[Formula (9.33)](../lean/CombUnipotent/Orbit/FullLevi.lean) directly uses the definitions of the full isometry group and a nonempty
Zariski open set. For any nilpotent GL block, first adjoin each of its column lengths twice, then apply the classical-type
collapse to obtain the unique induced orbit. After fixing the two Levi matrices, this orbit remains open and dense in the corresponding
translate of the nilradical. The CM formula used here has been proved. Counting (2.11) also requires distinguishing
the branches for the special orthogonal group, see the [corresponding geometric proof](../lean/CombUnipotent/CountingProof/LeviOrbit.lean).
[Signed diagrams](../lean/CombUnipotent/Orbit/SignedInduction.lean) and
[integer-linear extension](../lean/CombUnipotent/Orbit/InductionCycle.lean) verify the target orbit,
the signature and the coefficient of each term. [Real centralizer indices](../lean/CombUnipotent/Orbit/ParabolicIndex.lean)
proves A.6(b) and A.7(b), obtaining the multiplicities directly from Definition A.2. When the index in A.7(b) is 2,
choose a real vector $t\in\ker X^2$ such that $B(Xt,t)\ne0$, take the negative identity on $\langle Xt,t\rangle$
and the identity on its orthogonal complement to obtain a real isometry interchanging the two null lines.
[Identification of signed terms](../lean/CombUnipotent/Orbit/SignedBlock.lean)
reads the diagram from the positive and negative indices of the primitive Hermitian forms at each length and proves that rows originally of length at least 2
retain their signs after growing by two boxes, and that the same hyperbolic plane gives the $(1,1)$ required by (9.37).
[Reading diagrams from real nilpotent elements](../lean/CombUnipotent/Orbit/PrimitiveType.lean) verifies the row restrictions for the six classes of groups,
the Jordan column lengths and the total signature in (9.9). [Induction under Witt decomposition](../lean/CombUnipotent/Orbit/WittSignature.lean)
reads the diagrams at both ends simultaneously from the matrices and proves that the target diagram is a term of the source diagram with a unique parameter.
[Matrix realization](../lean/CombUnipotent/Orbit/MatrixInduction.lean) constructs each signed term in the reverse direction
and checks the coefficients given by the centralizer indices.
[The open orbit criterion](../lean/CombUnipotent/Orbit/ParabolicGeometry.lean) proves that in the real parabolic subalgebra,
an orbit meeting $\mathcal O_0+\mathfrak u_{\mathbb R}$ satisfies Definition A.1 if and only if it has the corrected partition.
[Computation on the ambient group](../lean/CombUnipotent/Orbit/AmbientOpen.lean) verifies the multiplicity at every point of the intersection,
and the [geometric induction map](../lean/CombUnipotent/Orbit/GeometricMap.lean) proves the integer-linear extension in (9.38).
Theorem A.3 and the comparison of wavefront cycles with weak associated cycles remain representation-theoretic inputs.

## 5. Implementation and scope of the proofs

The counting recurrence in [standalone.py](../standalone.py) is retained. For every input of good parity and every valid choice,
[countPBP_exact](../lean/CombUnipotent/CountingProof/Standalone.lean) proves that the legacy counting entry point in Lean
equals the length of the actual list of paintings. Type B is computed separately for each label. After multiplication by $2^{|\mathrm{PP}|}$,
the result is exactly the number of extended inputs with nonempty lift results under the same label.

[The original program audit table](../lean/docs/blueprints/program_audit.md) distinguishes the count for a single choice, the count for a single label and the full count for a specified signature.
The common shift for B and D in [`recursive.py`](../combunipotent/recursive.py) already uses $r_2-1$ correctly.
For the partition $1^{2n}$, the splitting coefficients of the three original type D terms are $1,n,n-1$, respectively.
The functions for C and M already account for the choice of the first pair. For the factors corresponding to the remaining choices, see
[the chapter on the original programs](../lean/blueprint/src/chapters/original_programs.tex).

Another discrepancy arises from the two sets compared by `run_tests`. Fix a label of ordinary type and write
$a=\mathtt{countPBP}$ and $m=|\mathrm{PP}|$. When successful, the direct entry point lists only diagrams for the empty choice,
while the package entry point lists diagrams for all choices. After removing the empty word, the former is contained in the latter,
and the [cardinality of the set difference](../lean/CombUnipotent/CountingProof/LegacyComparison.lean) is exactly
$a(2^m-1)$. This explains the comparison failure when primitive pairs are present. When `verify_pbp_bijection` uses the package's
full enumeration to check the dictionary, the two sides agree. [Descent verification](../lean/CombUnipotent/MYD/LegacyDescentCheck.lean)
covers every valid input record. For empty D, reading the first row directly causes an out-of-bounds access before the verification loop begins.

Three branches from B to M in the original implementation of `theta_lift_ils` use the old exponent.
[Separate recursions for shape descent and the choice set](../lean/CombUnipotent/MYD/LegacyAC.lean) gives term-by-term equalities for the mathematical branches.
The auxiliary function `compute_tail_symbol` sometimes misreads the bottom box on long tails,
but neither `countPBP` nor `compute_AC` calls it.
For the full tail signature and final box, use [PBP.paperTailSignature and PBP.paperTailSymbol](../lean/blueprint/src/chapters/tail.tex).
[Comparison of the old and new labels](../lean/CombUnipotent/MYD/StandaloneLift.lean) covers the actual descent chains and splitting terms,
and the [isomorphism of groups of cycles with integer coefficients](../lean/CombUnipotent/MYD/CycleTransport.lean) shows that coefficients and equality of cycles are preserved.
The [exact conditions for equality](../lean/CombUnipotent/MYD/LegacyCycleEquality.lean) of the old and new cycles are
$r_{8j+2}=r_{8j+7}$ for all $j\ge0$ in $B^\pm$ and $r_{8j+1}=r_{8j+6}$ in M,
with no additional conditions in C or D. Pad the row lengths with trailing zeros. When the conditions fail, the labeled supports are disjoint.
This comparison applies to [sequential calls starting from an empty or correct cache](../lean/CombUnipotent/MYD/LegacyBatch.lean).

`compute_AC` uses paintings on the special shape, with the choice set descending separately. The set of shapes varying with the choice in Counting
is given by DualPart.family, and the extended parameters in Construction are given by DualPart.extended.
[DualPart.computeAll](../lean/CombUnipotent/MYD/Algorithm.lean) retains every input
and distinguishes a failed descent check from a successful return of an empty list. Lean checks the stated paper specifications,
with no claim of line-by-line equivalence to the historical program on arbitrary inputs.

When further checking the original program against the [signature table for the six types](../lean/CombUnipotent/CountingProof/LegacyReport.lean),
first swap the two coordinates in type B if the first coordinate is odd. Nonempty inputs of ordinary type are
enumerated over all choices in the [recursive dictionary](../lean/CombUnipotent/CountingProof/LegacyDictionaryList.lean),
while the [entry point that reads the shape directly](../lean/CombUnipotent/CountingProof/LegacySpecialOutput.lean) enumerates only the special shape.
When `wp` is passed explicitly in B and D, the original program misreads the zero-based index 0 of the pair of rows 2 and 3 as 1.
[The type-by-type criteria for return values](../lean/CombUnipotent/MYD/LegacyOrthogonalOutput.lean) also prove correctness for both types when `wp` is omitted.
This indexing issue does not affect `compute_AC`.

For overall proof progress, see the [final chapter of the blueprint](../lean/blueprint/src/chapters/status.tex).
[The exhaustion proof](../lean/blueprint/src/chapters/exhaustion.tex) connects nonvanishing, parameter recovery and the cardinality upper bound
to Theorem 3.16(b) and lists the representation-theoretic assumptions used.

## 6. Impact on the main theorems

Theorem 2.27 of Counting gives a count for each fixed real group $G$, so checking only
$x=y=1$ is insufficient. Through Corollary 8.7 and Propositions 10.1 and 10.2, §8.4 uses the independence of the count at fixed signature
from $\wp$. The corrected common factor in §10.6 depends only on $\check{\mathcal O}$,
and all choices for the same partition are multiplied by the same factor. Thus the correction preserves the inductive comparison in Proposition 10.2.
[Independence.lean](../lean/CombUnipotent/CountingProof/Independence.lean)
All four types in Proposition 10.2 and the combinatorial identity in §8.4 have been proved directly. For each choice, the proof constructs
a bijection preserving the ordered signature, treating the two labels separately in type B. Nonempty choices contribute nothing in the two quaternionic types.
Thus the count given by Corollary 8.7 requires only the original factor, with the representation-theoretic proof of Corollary 8.7 considered separately.

Theorem 2.1 of Construction asserts unitarizability. The change of labels preserves the underlying diagrams, the coefficients of all terms and whether repetitions occur,
and is invertible, so the combinatorial separation argument can be transported along with the labels. This fact alone cannot establish the
unitarity of the representations. The parameters $\pi_\tau$ of the original construction must be defined uniformly using the corrected theta lifting.
Equalities for individual representations with the original indexing fixed and the specific labels of the associated cycle must use the corrected formulas.
For the unitary groups in Section 12, see also the [three-box test for Theorem 12.5](BMSZ_unitary_12_5.md).
Specifying [$g\otimes\bar h$ on p. 91](BMSZ_JAMS_review.pdf#page=10) preserves both initial characters and the printed recurrence.
With $g\otimes h$ the recurrence may yield zero and needs the smooth dual in the nonempty branch. The [conditional theorem](../lean/CombUnipotent/Unitary/Construction.lean) lists the representation-theoretic inputs.
The integral corrections change the general growth exponent in Proposition 6.12. The [additional inequality in Proposition 7.4](BMSZ_JAMS_review.pdf#page=4) is needed for the estimates only when both groups are noncompact, the type is quaternionic and $E=2$.
In the [final induction step of Theorem 10.9](https://jiajunma.github.io/unipotentrepn/reader.html#thm:induction_margin)
the row lengths satisfy $r_1\ge r_2$, so $D=r_1-r_2+\delta\ge\delta$ and the growth loss is zero.
For a single row, the source group is compact and the one-variable estimate applies directly. The comparison of actual representations also requires
[the inputs listed in Theorem 10.9](https://jiajunma.github.io/unipotentrepn/reader.html#thm:ten_10_9).
No counterexample to the main statements on classification, exhaustion or unitarizability has been obtained so far.

The connection between the two papers in the mixed case can be checked directly. First use
[the two inductions of standard modules](../lean/CombUnipotent/Theory/StandardSections.lean) and Counting (9.5)
to compute the character on the entire ordinary block. From [nonnegativity of the total multiplicity outside the block](../lean/CombUnipotent/Theory/DistributionPositive.lean)
deduce [irreducibility and pairwise inequivalence of the actual induced representations](../lean/CombUnipotent/Theory/StandardLabels.lean).
Then handle the [three restriction branches](../lean/CombUnipotent/Theory/StandardModels.lean) and return to the full group.
Given the geometric models, standard module comparison, good parity construction and identification of maximal stable ideals,
[classification on the quotient set](../lean/CombUnipotent/Theory/StandardApplication.lean) proves that the parameters
$(x,y)$ correspond precisely to the topological isomorphism classes of the original normalized induced representations in JAMS (2.2).
For the construction of these inputs on actual groups and the scope of application of the classical theorems, see the [blueprint](../lean/blueprint/src/chapters/status.tex).
