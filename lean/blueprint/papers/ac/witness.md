# Upper inclusion for the ordinary and metaplectic dual ideals

[AC companion](README.md) · [#399](https://github.com/jiajunma/unipotentrepn/issues/399) · [#400](https://github.com/jiajunma/unipotentrepn/issues/400) · [#222](https://github.com/jiajunma/unipotentrepn/issues/222) · [#223](https://github.com/jiajunma/unipotentrepn/issues/223) · [JAMS 2.1, 4.5–4.6](https://doi.org/10.1090/jams/1082) · [Ordinary Theorem 2.2 and metaplectic Theorem B](https://arxiv.org/pdf/2010.16089#page=4)

## W1. A sufficient test for the upper inclusion

Take the matrix enveloping algebra $U$ for a classical space of type $B,C,D,C^*,D^*$ or $M=\widetilde C$. Use the **full** complex isometry group $G$. The admissible dual rows $\check\lambda$ form a symplectic partition in $B,M$, an odd-size orthogonal partition in $C,C^*$ or an even-size orthogonal partition in $D,D^*$. Thus forbidden lengths have even multiplicity, including at multiplicity zero. Defining dimensions are those in [O5](oscillator.md#o5-the-longer-parameter-and-deletion-of-one-row). The empty partition is allowed when the dimensions permit. Let $\lambda$ be the half-neutral parameter, $\mathcal O$ the full complex shape with columns `fullColumns` of [the BV input](../../../CombUnipotent/BVDual/Input.lean), and $I_\lambda$ the greatest proper stable ideal at $\chi_\lambda|_{U^G}$ as constructed in [Z1](trace.md#z1-central-projection-and-the-correct-ideal). In $M$ this is the greatest proper ideal over the full center. Indeed every two-sided ideal is invariant under the symplectic group by P2 and U1. We prove
$$
 V(\operatorname{gr} I_\lambda)=\overline{\mathcal O}.
 \tag{W}
$$
Everything below is for the actual PBW filtration and actual conjugation on the enveloping algebra, with trace identification of the dual. No assertion is made for an arbitrary action unrelated to the matrices.

Here is a useful way to organize the upper inclusion. It suffices to produce **one** nonzero finite-length algebraic pair module $X$ for **some** classical real form with this complex algebra, such that

1. $U^G$ acts on $X$ by the required scalars,
2. the support of a good filtration on $X$ is contained in $\overline{\mathcal O}$.

Indeed $J=\operatorname{Ann}_U X$ is proper, contains the invariant kernel and has $V(\operatorname{gr}J)\subseteq\overline{\mathcal O}$ by [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions). Its stable core is a finite intersection of conjugates by N1, so has the same upper inclusion and still contains the invariant kernel. It is contained in $I_\lambda$. Taking leading ideals preserves inclusion. Taking zero sets reverses inclusion, yielding the desired upper bound.

The advantage of choosing the real form is that we can always work in $B,C,D,M$, with an unrestricted orthogonal signature. A complex isometry exists between the original space and this chosen model, by paired bases for alternating forms and diagonalization with square roots for symmetric forms. It induces a filtered isomorphism, respects the trace, takes full conjugation to full conjugation and transports the Jordan tests unchanged. Transport the Cartan and positive roots along it. Changing paired bases gives another such conjugation. The invariant character depends only on the squared parameter list by Z4. This proves the comparison also for $C^*,D^*$ even if the original real form has no signed orbit of the required shape.

## W2. Construction at good parity

Suppose first that all rows are even in $B,M$ or odd in $C,D$. The columns are the ones calculated in [H2](histories.md#h2-checking-the-shapes), by [`bvFull_good`](../../../CombUnipotent/Orbit/BVFull.lean). We prove a little more. For **every** permitted signed diagram $F$ on that complex shape, in the signature it determines, one can arrange that the weak cycle of $X$ at $F$ is strictly positive. Such a diagram exists. In [D1](signed.md#d1-the-sign-convention) split the multiplicities that must be equal in halves, which is possible by the partition condition. Assign either sign to each free chain. For $C,M$ even chains contribute equal total dimensions to the two eigenspaces and the odd chains occur in opposite pairs, giving the required split signature.

Use induction on the number of dual rows.

* At the empty partition the possibilities are an orthogonal line in $B$, the zero orthogonal space in $D$ and the rank-zero double cover in $M$. Take a line with trivial action in the first two cases, and with the nontrivial deck action in the last. The Lie algebra is zero and the cycle has rank one at the only signed orbit for its signature. A single row $[1]$ in $C$ will be covered by a step, with a zero-dimensional target.
* At a nonempty partition delete the first row $x$, going to the dual type. In H2 the new shape has columns $(q+d,c_3,c_4,\ldots)$ where $q=c_2$ for the present shape and $d=0$ or $1$. At $d=1$ the target is $C$ or $M$ with its first two columns equal and the source is orthogonal. At $d=0$ no restriction on those columns is needed for the algebraic argument. In particular the descent is regular.
* Choose as source diagram $A=\operatorname{tail} F+e$, adding at length one only. Use $e=0$ at $d=0$ and either one signed line at $d=1$. This is permitted by D1, because shortening by one interchanges the two parity tests and the extra orthogonal line has unrestricted sign. The preceding complex column formula gives exactly the underlying shape of $A$. Its total signs define the source signature. The construction in [T1–T2](doubling.md#t1-a-point-of-the-joint-space) supplies the joint point with this pair of diagrams.
* By induction take the preceding module with positive coefficient at $A$. At $d=0$ the quotient kernel at $F$ is just the source deck group. The representations constructed at metaplectic stages are genuine and a metaplectic source is paired with an odd orthogonal target. Its product with the vacuum is trivial on the deck group. For a linear source there is no deck condition. Thus the predicted coefficient is positive. At $d=1$ take the untwisted module and its determinant twist. Both have the required invariant character and bound. The sum of the predicted coefficients at $F$ is the positive coefficient at $A$ by the two complementary idempotents in T2. Use a choice with positive coefficient. Only existence of one choice is needed, so no ordering of irreducible stabilizer labels is involved.
* Take the **full algebraic lift** of the chosen module. Its finite length follows from [V5](passage.md#v5-the-common-relation-space) and the [algebraic length theorem](../../../CombUnipotent/AC/RealizedLength.lean). Its upper bound is J1 and J6 with the good symbol quotient of V7. By [K1–K4](strictness.md) its coefficient at $F$ is the predicted one, so the module is nonzero. At a metaplectic target its deck involution acts by the genuine vacuum character. By [O6](oscillator.md#o6-scalar-action-on-all-three-lifts) the action of the invariant center has exactly the enlarged parameter. The determinant twist on a previous step did not change any Lie derivative.

This terminates at the indicated seeds. It uses no integral lift or convergence assertion, no lower bound for the dimension of a central quotient and no prior knowledge of (W). In particular the nonvanishing in this construction is independent of the one for prescribed paintings in H4.

**Small check.** In $M$ with dual rows $[2,2]$, the target columns are $(2,2)$ and the source is $B$ on a three-space with columns $(3)$. The source nilpotent is zero. Each of the two length-two target chains shortens to a line and one extra orthogonal line is needed. A reflection on the extra line can kill an entire chosen one-dimensional fibre. Exactly one of the two determinant tests survives for such a fibre. The shifted source entry is $1/2$ and the new entry is $1/2$, including when both chains have the same bottom sign.

## W3. Induction on an algebraic module without a globalization

For a mixed parameter we will add a pair of rows of length $\kappa>0$ in each step. Work in $B,C,D,M$ and enlarge the two signature entries by $\kappa$ each. Use $K,H,a,E$ as in [C1](compact.md#c1-the-actual-groups), and write
$$
 \mathfrak q=\mathfrak l+\mathfrak n,\qquad
 \mathfrak l=\mathfrak{gl}(E)\oplus\mathfrak g',\qquad
 \mathfrak g=\mathfrak k+\mathfrak q,\qquad
 \mathfrak h=\mathfrak k\cap\mathfrak q .
$$
Let $X$ be the previous nonzero finite-length pair module. Give it the additional scalar action on the linear factor with **zero** Lie derivative. In the linear cases use the trivial character. In type $M$ the compact Levi has the description
$$
 H=\big(\widetilde{\mathrm O}_\kappa\times\widetilde K'\big)/
          \langle(-1,-1)\rangle,\qquad
 \widetilde{\mathrm O}_\kappa
   =\{(b,u): b\in\mathrm O_\kappa,\ u^2=\det b\}.
$$
Here $\widetilde K'$ denotes the compact group with its sheet and $-1$ denotes each deck element. This follows by multiplying the two determinant roots in the block decomposition of the $i$-eigenspace of $L$. Use $(b,u)\mapsto u$ on the first factor. It has zero compact derivative, and the two genuine actions make the tensor product descend. This works with a zero residual space. Denote the resulting $H$-action by $\sigma$.

Extend the old Lie action to $\mathfrak q$, killing $\mathfrak n$ and acting on $\mathfrak{gl}(E)$ by the scalar functional
$$
 \rho_{\mathfrak n}(Y)+z\operatorname{tr}(aY),
 \qquad \rho_{\mathfrak n}(Y)=\tfrac12
               \operatorname{tr}(\operatorname{ad}Y|_{\mathfrak n}).
$$
Here $z$ is the variable of C4 and $z=0$ is the desired value. The half-trace is zero on $\mathfrak g'$ by the block description. The off-diagonal block uses the defining representation of $\mathfrak g'$ of trace zero, and the last corner uses only $E$. Both displayed functionals vanish on the compact block $\mathfrak h$ and on the derived Levi. Write $\tau_z$ for this normalized Lie representation and also for its extension to $U(\mathfrak q)$. It is $H$-covariant and agrees with $d\sigma$ on $\mathfrak h$.

On $\mathcal I=(\mathbf C[K]\otimes X)^H$ impose the same convention $F(kh)=\sigma(h)^{-1}F(k)$ as in C3. This space is nonzero. Given $v\ne0$, the regular function $h\mapsto\sigma(h)^{-1}v$ on $H$ has values in a finite-dimensional span. Extend each coordinate polynomial to $K$ using that $H$ is closed in this affine group. If $F_0$ is the extension, average $k\mapsto\sigma(h)F_0(kh)$ in $h$ on the compact real form. The translates lie in a finite-dimensional space. The result is covariant over $H$ by density, and its value at $1$ is $v$. Compact multiplicities are finite by the Hom computation in C3. Left translation by the target deck element has the same sign as its action in $\sigma$, so the new module is genuine in type $M$.

We verify that the formal differential formula defines a representation even before $X$ is known to come from a smooth representation. Let $S$ be the antiautomorphism negating Lie elements. For $Z\in\mathfrak k$ use $R_ZF(k)=dF(k\exp tZ)/dt|_0$, equivalently the algebraic differentiation in the tangent direction $kZ$. These derivatives extend to $U(\mathfrak k)$ with the same order of multiplication, as one checks on matrix entries and then by the derivation law. By ordered bases, multiplication is a vector space isomorphism
$$
 U(\mathfrak k)\otimes_{U(\mathfrak h)} U(\mathfrak q)
          \longrightarrow U(\mathfrak g).
$$
Indeed order a complement of $\mathfrak h$ in $\mathfrak k$, then $\mathfrak h$, then a complement of $\mathfrak h$ in $\mathfrak q$. The two sides have the same ordered PBW basis. Define the jets
$$
 \Psi_F(k,bc)=\tau_z(S(c))\,R_b F(k),\quad
 b\in U(\mathfrak k),\ c\in U(\mathfrak q).
$$
The relation $R_YF=-\tau_z(Y)F$ for $Y\in\mathfrak h$ proves balance by moving $Y$ across the tensor sign. Equivalently $\Psi_F(k,1)=F(k)$, a fixed compact letter on the left differentiates by $R_Z$, and a parabolic letter on the right acts by $-\tau_z(Y)$. These properties determine the jets. The formula and covariance give
$$
 \Psi_F(kh,u)=\sigma(h)^{-1}\Psi_F(k,\operatorname{Ad}(h)u).
$$
Check it first on $bc$ by right translation and then use the PBW basis.

For $Y\in\mathfrak g$ put $Y_k=\operatorname{Ad}(k^{-1})Y$ and
$$
 (\pi_z(Y)F)(k)=-\Psi_F(k,Y_k).
$$
This is regular and covariant by the preceding formula. For every fixed $u\in U(\mathfrak g)$,
$$
 \Psi_{\pi_z(Y)F}(k,u)=-\Psi_F(k,Y_k u).
 \tag{W3}
$$
The right side has the prescribed value at $1$ in the word variable. It satisfies the parabolic rule on the right. Differentiation by a compact $Z$ on the left produces $ZY_k u-[Z,Y_k]u=Y_k Z u$ inside the jet, proving the compact rule. Uniqueness gives (W3). Thus the commutator on $F$ at $k$ gives $\Psi_F(k,Y'_kY_k-Y_kY'_k)$ for the ordered pair $Y,Y'$, as required. Left translation on $K$ commutes with the $R_Z$ and replaces $Y_k$ by the appropriate conjugate. This gives compact covariance. For $Y\in\mathfrak k$ the formula is the derivative of left translation. We have constructed a pair module.

Splitting $Y_k=Z+U+N$ now gives exactly the formula in C4. The proofs in C4–C7 use only this formula, compact multiplicities, the good symbol bound for $X$ and the pair axioms verified here. They apply, proving finite length at $z=0$ and
$$
 \operatorname{Supp}\operatorname{gr}\mathcal I
  =\{x:(x,0)\in\overline{
       \{(\operatorname{Ad}(k)(sa+y),s):
         s\ne0,\ y\in\operatorname{Supp}\operatorname{gr} X,\ k\in K\}}\}.
 \tag{W3a}
$$
Only inclusion from left to right will be used.

## W4. Central projection and the half modulus

Use a Cartan adapted to $E,V',LE$ with the $E$ coordinates first, and positive roots of Z2 containing the radical. Adding the positive radical roots to the positive Levi roots gives
$$
 \rho_{\mathfrak g}=\rho_{\mathfrak l}+\rho_{\mathfrak n},
 \qquad \rho_{\mathfrak l}=(\rho_{\rm gl},\rho_{\mathfrak g'}),
 \qquad (\rho_{\rm gl})_i=(\kappa+1)/2-i .
$$
The radical half sum is precisely the half-trace above on the Cartan. For $c\in U^G$ the rule (W3) gives, at $z=0$,
$$
 (\pi_0(c)F)(k)=\Psi_F(k,S(\operatorname{Ad}(k^{-1})c))=\Psi_F(k,c).
$$
Here we used $S(c)=c$ from O3 and invariance under the full matrix compact group.

Order PBW with the opposite radical first, Levi second and radical last. Denote the pure Levi term by $c_{\mathfrak l}$. Every other term has a right radical letter, since $[a,c]=0$ and any negative $a$-degree must be balanced by positive degree. The last letter kills the jet. Hence
$$
 (\pi_0(c)F)(k)=\tau_0(S(c_{\mathfrak l}))F(k).
$$
The block decomposition is preserved by the full Levi. Therefore $c_{\mathfrak l}$ is invariant under $\mathrm{GL}(E)\times G'$ including the full residual orthogonal group. It is a sum of tensors in the two invariant centers. To see this choose independent second factors, use invariance under the first group and then use independent first factors for the second group. This deals also with an abelian or zero residual Lie algebra.

For any Levi parameter $\mu$,
$$
 \chi^{\mathfrak l}_{\mu}(c_{\mathfrak l})
        =\chi^{\mathfrak g}_{\mu+\rho_{\mathfrak n}}(c).
 \tag{W4}
$$
Indeed the two PBW evaluations set the Cartan to the very same highest weight $\mu-\rho_{\mathfrak l}$ and discard precisely the same non-diagonal words. On the residual invariant center $S$ is the identity. On the scalar linear representation it replaces $\rho_{\mathfrak n}$ by $-\rho_{\mathfrak n}$, by reversing scalar products and negating each letter. Thus if the previous invariant parameter is $\lambda'$, the scalar acting in the jet is the left side of (W4) at
$$
 \mu=(\rho_{\rm gl}-\rho_{\mathfrak n}|_E,\lambda').
$$
The right side gives the new parameter $(\rho_{\rm gl},\lambda')$. This cancellation explains the use of the **positive** half modulus in W3 and the reversal of parabolic words. It is valid independently of a determinant sign on the linear compact group.

The half-neutral parameter of two new rows of length $\kappa$ adds exactly this string up to signed permutation. Each positive magnitude occurs twice, once for each sign in $\rho_{\rm gl}$. If $\kappa$ is odd the two central zero weights contribute one additional coordinate. This checks the invariant character even with an unpaired zero already in the old partition, and includes nonintegral entries.

## W5. All power ranks from three polynomials

Remove pairs of equal bad rows from $\check\lambda$, obtaining the good partition $\xi$. Bad lengths are odd for $B,M$ and even for $C,D$. They occur in pairs by the dual orbit condition. In $C$ the odd total size leaves a nonempty good part. In $B$ an empty good part uses the orthogonal line. The other empty good parts are covered by W2. Build the module by W2 and then W3, inserting pairs one at a time in any order, with the parameter given by W4.

At an individual step let $c'$ be the old column list. The new list $c$ is the decreasing merge of $c'$ with $\kappa,\kappa$. This follows by applying [`bvFull_mixed`](../../../CombUnipotent/Orbit/BVFull.lean) to the same good part with the preceding and enlarged lists of bad pairs. The theorem gives equality of entries with zero padding, exactly what the power tests need. Write $r_j(c)=\sum_{i>j}c_i$ for $j\ge0$, starting indices at one. For $s\ne0$ and $x=\operatorname{Ad}(k)(sa+y)$ on the family in (W3a), every subset $B\subseteq\{1,-1\}$ gives
$$
 \operatorname{rank}\left(x^j\prod_{\beta\in B}(x-\beta s\,1)\right)
 \le r_j(c')+(2-|B|)\kappa .
$$
On the middle block each extra factor is invertible because $y$ is nilpotent. On each of the two end blocks the product kills just the selected eigenvalue. The bounds are closed polynomial conditions by minors. Specialize to $s=0$ and fix $i\ge0$. Choosing $j=i-|B|$ gives
$$
 \operatorname{rank}x^i\le
 \min_{0\le b\le\min(i,2)}
       \big(r_{i-b}(c')+(2-b)\kappa\big)=r_i(c).
 \tag{W5}
$$
For the last equality, deleting the largest $i$ entries from a union minimizes the sum left. Among deletions using $b$ new entries this sum is just the displayed expression. Allow padding by zeros. The formula includes nilpotence by taking $i$ large. The [full orbit closure criterion](../../../CombUnipotent/AC/Boundary.lean) gives the required upper bound. Thus the construction does not use an identification of a flag fibre or any multiplicity computation for parabolic induction.

**Check at a pair of short columns.** Take type $C$, good rows $[5,3,1]$, then add $[2,2]$. The old columns are $(4,4)$, and the new ones $(4,4,2,2)$. At $i=2$ the three candidate bounds in (W5) are $4,6,8$, at $i=3$ they are $4,2,4$, and at $i=4$ the last one gives zero. The string to append is $(1/2,-1/2)$. This check uses all three minima at successive indices. For an insertion between unequal old columns take $C$ with $[9,3,1]$ and $[6,6]$, giving $(8,6,6,4)$.

## W6. Equality, including both components

The module constructed in W2–W5 has the two properties of W1 and is nonzero at every step. Consequently $V(\operatorname{gr} I_\lambda)\subseteq\overline{\mathcal O}$. On the other hand [N1](detection.md#n1-the-two-estimates) gives $\dim V(\operatorname{gr} I_\lambda)\ge\dim\mathcal O$. Every other full shape in the closure has strictly smaller dimension by P3. There are finitely many, so this variety meets $\mathcal O$. The variety is stable under **all** isometries by filtered conjugation and stability of $I_\lambda$. It therefore contains the full orbit and its closure. This proves (W), including both special-orthogonal components if the partition is very even. In particular the argument does not select a sign of a nonzero Pfaffian in order to obtain a full-group assertion.

For a direct induction on the PBW quotients themselves at good parity use [SR1–SR5](single-reduction.md). It also supplies the top reduced ideal. The argument on this page instead produces pair modules as witnesses.

For all mixed lists [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair) applies directly to the ideals too, avoiding the choice of a witness or its globalization.

For the application in [JAMS Lemma 4.6](https://doi.org/10.1090/jams/1082) retain just W1–W2 and W6 with the good case of L1–L5. For [#222](https://github.com/jiajunma/unipotentrepn/issues/222) and [#223](https://github.com/jiajunma/unipotentrepn/issues/223) use all six steps, with the identification of [the canonical character](../../../CombUnipotent/Theory/JAMSCharacter.lean) in Z1 and the matrix-to-symbol comparison of B1–B2. The proposed intermediate declarations are `BMSZ.AC.Witness.predecessor`, `good_module`, `compact_induction`, `induced_character` and `mixed_upper`. The resulting targets are `BMSZ.Theory.BVDual.Datum.Ordinary` and `Metaplectic` for the registered actual presentations. The proof uses the rank table for dual partitions on its own. It does not assume a link from the dual partition to the variety of a primitive ideal.
