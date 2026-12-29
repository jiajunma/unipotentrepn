# Scope of AC injectivity and obstructions from mixed parity

The page numbers below refer to the printed page numbers of the two papers Counting v4 and Construction in the repository. Write M for $\widetilde C$ in Construction. For B and D, use the full orthogonal groups of that paper. Fix an ordered real form and a dual orbit $\check O$, and let $O=d_{\rm BV}(\check O)$. The strong AC map in question is

$$\operatorname{Unip}_{\check O}(G)\longrightarrow
K(O)=\bigoplus_{\mathcal O\subset O\cap\mathfrak p^*}K(\mathcal O),
\qquad\pi\longmapsto AC_O(\pi).$$

Each component retains the class of the equivariant vector bundle. Weak AC retains only the rank of each component and becomes the wavefront cycle under the Kostant–Sekiguchi correspondence. See Construction §§4.1, 5, 8.1, 9.6. If one considers the disjoint union over ordered real forms, the target also retains the real form, or the real form can be read off from a nonzero signed diagram.

The six-type theorem is accessible from the [complete proof for good parity](ac_injectivity.md).
The Lean sources for the mixed case include [flag recovery](../../CombUnipotent/MYD/MixedACFlag.lean),
[orbits of the starred types](../../CombUnipotent/MYD/MixedACStar.lean),
[counterexamples in four types](../../CombUnipotent/MYD/MixedACCollision.lean) and
[the twisting criterion and the orthogonal family](../../CombUnipotent/MYD/MixedACTwist.lean).

## Conclusions

* For B, C, D, M of good parity, see the ACUniform series for the necessary and sufficient conditions for strong AC to be injective on all ordered real forms. For B and D, exclude $r_{2j+2}=r_{2j+5}>0$, and for C and M, exclude $r_{2j+3}=r_{2j+6}>0$, $j\ge0$. Thus the absence of four consecutive equal rows suffices. Necessity is an assertion across all real forms and cannot be strengthened to necessity on each preassigned real form. This uses extended paintings, primitive choices and the determinant bit of the full orthogonal group, with no extra bit for the empty diagram in D. At the packet level, it also uses Construction Thms 5.1, 5.2 and the exhaustiveness in §3.
* If mixed parity is allowed, each ordinary type has an infinite family of counterexamples on some fixed real form with no four consecutive equal rows, and even the weak AC of each collision has only one term of multiplicity one. See the proof below.
* For C* and D*, wavefront sets already distinguish the representations for arbitrary parity, with no restriction on row lengths. Here we use the whole-orbit convention of Construction. Among the purely bad-parity very even branches of D*, only the relevant branch is nonempty. See the proof below.
* For U(p,q) and the corresponding double cover, when the relevance conditions hold, the proof of Counting Thm 7.7 (page 52) already states explicitly that distinct representations have distinct wavefront sets. Remark 7.8 allows the wavefront set in the mixed case to have several top-dimensional orbits. This result gives injectivity of strong AC. The good-parity AOD bijection following Construction Thm 12.5 does not itself cover the mixed case.
* For the ordinary types, whenever a nonempty packet has a bad-parity row, weak AC generally cannot make the strong distinctions above. By Counting §2.4, Thm 2.12, the all-trivial and all-sign paintings of the bad-parity factor $\mathrm{GL}_b(\mathbb R)$ give distinct representations differing by a sign twist and having the same wavefront cycle. For M, first multiply by the fixed genuine character of (2.6). Fixing the same residual representation, Construction Thm 2.3 and App. A Thm A.3 give distinct representations with the same weak AC. This step alone does not imply a collision of strong AC. The nontrivial determinant bit in B and D of good parity is likewise invisible to weak AC.

## Counterexamples to strong AC injectivity in the four ordinary types

Take $n\ge4$, odd for B and M and even for C and D. Write $(d^n)$ for the rectangle with $n$ rows of length $d$ each. Take the following dual partitions, real forms and good-parity parts.

| Type | $\check O$ | $\check O_g$ | $G_g$ | $G$ | $d$ |
|---|---|---|---|---|---|
| B | $(n,n,n-1)$ | $(n-1)$ | $O(n,0)$ | $O(2n,n)$ | 1 |
| D | $(n,n,n-1,1)$ | $(n-1,1)$ | $O(n,0)$ | $O(2n,n)$ | 1 |
| C | $(n+1,n,n,n-1,1)$ | $(n+1,n-1,1)$ | $\operatorname{Sp}_{2n}(\mathbb R)$ | $\operatorname{Sp}_{4n}(\mathbb R)$ | 2 |
| M | $(n+1,n,n,n-1)$ | $(n+1,n-1)$ | $\widetilde{\operatorname{Sp}}_{2n}(\mathbb R)$ | $\widetilde{\operatorname{Sp}}_{4n}(\mathbb R)$ | 2 |

1. Construction (2.3)–(2.9) and Counting §2.6 give $\check O_b'=(n)$, $n_b=n$ and the real forms in the table. All inputs are valid, and only $n$ occurs twice. The positive row lengths of the good-parity part are distinct, so it is quasi-distinguished. Construction Def 4.5 gives $O_g=(d^n)$. Counting Lemma 2.17 or Construction (9.33)–(9.35) gives $O=((d+2)^n)$. Here two columns of height $n$ are added.
2. Take the signed diagram $E$ in $O_g\cap\mathfrak p_g$ with $(n,0)$ only at length $d$. Construction (9.9)–(9.12) gives its ordered signature as $(n,0)$ in B and D and $(n,n)$ in C and M. The centralizer decomposition in §9.3 gives $\mathrm O(n,\mathbb C)$ as the Levi factor of the stabilizer, taking its inverse image in the double cover of the complexified compact group for M. The unipotent radical has no nontrivial algebraic characters. Since $n\ge4$, the Levi Lie algebra is semisimple, and the differentials of all algebraic characters of the stabilizer vanish, including that of the top exterior power of the adjoint action used in Definition 4.2. Thus both the trivial and determinant line bundles are admissible. For M, first multiply by the genuine square root of (4.7), and the quotient of two genuine characters descends to $\mathrm O(n,\mathbb C)$. This gives exactly two residual AODs. Thm 5.3(b) for the good-parity part gives two distinct residual representations, each with weak AC exactly $[E]$.
3. Counting (2.4) on page 8 and Thm 2.12 give the two GL factors for $(n)$, the trivial character and $\operatorname{sgn}\det$. For M, following Construction (2.6) on page 8, first pull back and then multiply by the fixed genuine character. The external tensor product with the residual genuine representation descends to the central product. By Thm 2.3, the four parameters give four distinct packet members on the same real form.
4. Here the GL factor is a one-dimensional character satisfying the extension requirement of Prop 9.5. $\kappa=n=c_1(O_g)\ge c_2(O_g)$, $\delta_0=0$. Thus (9.36) or (9.37) adds two zero terms, and (9.38) gives the same weak AC $[F]$ for all four representations, where $F$ has $(n,0)$ only at length $d+2$, with coefficient one. This does not use the negative-defect branch.
5. Construction §8.1 (pages 47–49) constructs AC from sums of actual equivariant bundles, so positivity and multiplicity one force strong AC to consist of a single equivariant line bundle on $F$ alone. The central kernel for M still acts by the genuine character on the filtration and the associated graded object. Repeating the stabilizer computation of Step 2 for $F$ gives at most two line bundles in all (required to be genuine for M). The four distinct representations have only two possible strong ACs, so injectivity fails. Here we have neither assumed that the AC of every mixed packet lies in the admissible span nor used an unknown strong induction formula.

For B and D, one can also give a pair directly. Take $\chi$ to be the component character given by $\det_+$ on $K=O(2n)\times O(n)$. Its restriction to the Levi is the external product of $\operatorname{sgn}\det$ and the residual determinant, interchanging the two GL choices, so $\pi\otimes\chi\not\simeq\pi$. The rows of length three in the target $F$ occur twice in the positive space, so $\chi$ is trivial on its stabilizer and fixes strong AC. See (4.6), (9.17). This $\chi$ is a one-sided character, distinct from the full determinant of Prop 12.1. For a nonempty purely bad-parity full orthogonal packet in D, one can also use $\det_+$ with the all-trivial and all-sign GL paintings. In this case all row lengths are even, the Levi of the stabilizer is a product of connected GL factors, and the one-sided character is trivial on it. One must not identify the full O packet and the two oriented SO packets with a single parameter set without justification.

## Results for all parities in the starred types

1. Write $\check O=\check O_g\sqcup 2\check O'_b$. Counting §2.4, Lemma 9.2 show that the parameter for $\mathrm{GL}_{b/2}(\mathbb H)$ is unique. Construction Thm 2.3 gives exhaustiveness of induction, and §12.1 on page 89 explains that for a nonempty very even double orbit in D*, precisely the relevant branch occurs. By Construction Thm 5.3 and the subsequent Remark on page 32, the representations of the nonempty good-parity part are distinguished by their respective single residual real orbits, with weak AC coefficient one.
2. The external representation-theoretic inputs are Construction App. A Defs A.1–A.2, Thm A.3 and the Schmid–Vilonen correspondence. The GL factor can be induced from trivial representations as in Counting §2.4, and the complexification of its wavefront orbit has partition $(\check O'_b)^t$. For GL induction here one can directly take the Jordan flag with the prescribed columns. The maximal-rank condition is a nonempty open condition, also on real points. Thus each chosen representation has nonempty top-dimensional wavefront support. Take any point $T$ in it. After conjugation it lies in the sum of the inducing Levi orbit and the nilpotent radical. Transporting the flag back gives a real invariant isotropic subspace $P$, the columns of $T|_P$ are the rows of $\check O'_b$, and the block on $P^\perp/P$ belongs to the corresponding residual real orbit. Counting (2.11) gives the top-dimensional complex shape. Compatibility of the open intersection with the complex shape also follows from the Zariski density of the real slice in the complex slice and the openness of the maximal-rank conditions on powers.
3. Counting Lemma 2.17 asserts only uniqueness of the conjugacy class of the flag. What is actually used here is the stronger pointwise uniqueness. The raw BV columns are the sorted merge of the good-parity BV columns and two copies of the bad-parity columns, with no collapse, so `Counting.eq_2_11` and `Orbit.Levi.unique_flag` in the repository uniquely recover $P$ at each $T$. This also recovers the signed orbit of the operator on the real middle quotient. The induced supports of two distinct residual parameters have no common point. Wavefront sets alone suffice for injectivity, so both weak and strong AC are injective. This argument does not require $\kappa\ge c_2$ from (9.34).
4. In Lean, `MixedACFlag.lean` proves uniqueness of the real middle quotient and its signed diagram, and `MixedACStar.lean` uses actual `Induced` parameters to prove disjointness of orbit sets and the conditional packet-level result. The external inputs require only that the parameters be exhaustive, that each top-dimensional wavefront support be nonempty and its points admit the above flag, and that equal ACs give equal wavefront supports. Packet injectivity itself is not assumed.

## A mixed family with injective AC in type M

Let $d>0$ be even and $k>0$ odd. Arrange $d,d,k,k$ in decreasing order to obtain the dual partition.
It has no four consecutive rows of equal length. The good-parity part is $(d,d)$, the half bad-parity partition is $(k)$,
the ordered signature of the full group is $(d+k,d+k)$, and the residual signature is $(d,d)$.

**Recovering the parameter from the residual weak support.** Write $t$ for the residual label and $w(t)$ for its weak cycle.
Combining Construction (11.33) on page 86 with the truncation criterion of Proposition 11.8, let $(p,q)$ be the type B signature after descent,
so that the set of signatures obtained by applying naive descent once more to each diagram in the support is

$$
\begin{cases}
\{(p-1,q),(p,q-1)\},&\text{if the final letter of the descended painting is }\mathtt d,\\
\{(p-1,q)\},&\text{otherwise}.
\end{cases}
$$

This set determines $(p,q)$ and the final bit $\varepsilon$. The type B dual partition after descent is $(d)$,
and the BV diagram has only one column. With the external determinant bit fixed at zero, the first marking $(p,(-1)^\varepsilon q)$
uniquely recovers the descended parameter by Lemma 11.1(b). The original first pair is balanced, so the choice bit must be zero,
and Proposition 11.16 inverts the painting. Thus the weak support alone recovers $t$.
In fact, the labeled residual weak support has exactly two points.
See [weak support recovery](../../CombUnipotent/MYD/MixedACMResidual.lean)
and [two-term support and the two GL choices](../../CombUnipotent/MYD/MixedACM.lean).

**Distinguishing the general linear factors.** Let $a$ be a single-column GL painting and $b(a)\in\{0,1\}$ the sign bit determined by the bottom box.
When $d\le k$, for any nonzero complex number $c(t)$ depending on $t$, the following two quantities jointly determine $(a,t)$.

$$
\left(\operatorname{Ind}_k w(t),\quad c(t)(-1)^{k b(a)}\right).
$$

The residual BV column heights are $(d,d)$, so (9.34) requires precisely $k\ge d$.
Signed induction at fixed column heights and signature sends nonzero cycles to nonzero cycles, so applying it to differences recovers $w(t)$.
Then dividing by $c(t)$ gives the GL sign bit since $k$ is odd.
For the same residual label, the two GL choices give the same first term and different second terms.

**The conclusion for the entire representation packet has additional hypotheses.** Construction Theorems 2.3, 5.2 and the residual cycle comparison are needed
to realize these parameters, and (9.38) gives the weak cycle. Fix the same central lift of $-I$,
and absorb the fixed genuine character of (2.6) and the residual central value into $c(t)$.
The quotient of the two GL characters is $\operatorname{sgn}\det$, which takes the value $(-1)^k$ on $-I_k$.
By §8.1, the central scalar is preserved on the associated graded object and on nonzero top-dimensional equivariant bundles, so equal strong ACs give the same central value.
Under these inputs, strong AC is injective. Lean lists these external inputs as hypotheses of the theorem
`Metaplectic.packet`.

**If $k<d$, (9.38) cannot be applied.** The [flag version](../../CombUnipotent/MYD/MixedACMFlag.lean)
applies to every positive odd $k$. It requires that equal strong ACs give equal top-dimensional wavefront supports,
that each top-dimensional point come from a residual orbit in $w(t)$, and that every residual orbit occur at some top-dimensional point.
The last condition is important for supports with several terms. Construction Appendix A Definitions A.1, A.2 and Theorem A.3
provide the required framework for orbit induction and positive multiplicities. Identifying this support with the real flag support above is an external input.
Taking the middle quotient pointwise then recovers the entire residual support, and the central character argument remains unchanged.
Throughout, no assumption is made about how markings pass through parabolic induction.

## Criteria for the general mixed case

* **Equality classes of weak AC.** By the same pointwise flag recovery argument, the induced top-dimensional supports of distinct residual real orbits are disjoint. The wavefront cycle of the bad-parity GL factor is independent of the sign. Together with the positive integer coefficients of induction, this allows the coefficient of each residual orbit to be read off from a point of the induced support (by dividing by the same fixed positive integer). Thus weak ACs are equal if and only if the residual weak ACs are equal. For a fixed real form, injectivity of strong AC can be tested one weak fiber at a time.
* **Conditions under which twisting suffices to distinguish representations.** If any two distinct representations in a weak fiber differ by a component character that is nontrivial on the stabilizer of at least one support term of multiplicity one, then strong AC separates the pair. This is because tensoring a line bundle with a nontrivial character changes it. If a character is trivial on every stabilizer throughout the weak support and changes the representation, a strong AC collision necessarily occurs. Both statements require only (4.6), (9.17) and compatibility with twisting in §8.1. In B and D, a row of odd length $i$ starting with a positive sign detects the parity contribution of $\det_+^{(i+1)/2}\det_-^{(i-1)/2}$, and a row starting with a negative sign interchanges the two exponents. The Levi for even lengths is connected and does not detect component characters.
* **The exact boundary for a family with bad-parity rows in the mixed case.** Retain the compact good-parity part and $n$ for B and D in the table, and replace the bad-parity rows by $(k,k)$, with $k>0$ and $k\equiv n\pmod2$. Take $O(n+k,k)$. There are exactly two residual representations, the trivial and determinant representations, and two GL representations, giving four in the entire packet. The component characters on the two sides restrict to $(\operatorname{sgn}\det,\det)$ and $(\operatorname{sgn}\det,1)$ respectively on $GL_k\times O(n)$, so they act freely and transitively on the four representations. When $k<n$, by (9.36) all weak ACs are the same diagram with multiplicity one, with $k$ rows of length three starting with a positive sign and $n-k$ rows of length one starting with a positive sign. The restrictions of the two determinants to $O(k)\times O(n-k)$ are independent, and strong AC is injective. When $k\ge n$, all $n$ rows of length three start with a positive sign, and there are also $k-n$ balanced rows of length two. The character $\det_+$ is trivial on the stabilizer, and strong AC is not injective. The precise conclusion is that $k<n$ if and only if strong AC is injective. No strong induction formula is used here.
* **A sufficient condition for M.** Assume that wavefront sets already distinguish the members of the residual good-parity packet and that the bad-parity part consists of exactly one pair of odd rows $k,k$. The two GL choices take opposite values on $-I_k$. Fixing the same central lift of $-I$ in the covering group, the two induced representations have opposite central character values there. This central element acts trivially on the adjoint space, and the eigenvalue is preserved on nonzero AC. Thus strong AC separates the two choices for the same residual representation. Pointwise flag recovery separates distinct residual representations. Here one must never replace “residual strong AC is injective” with the stronger “wavefront sets distinguish the residual representations” without explicitly saying so.
* **Capacity bound.** If all terms in a fixed weak fiber have multiplicity one and the corresponding stabilizers allow only finitely many line bundles, the size of that fiber cannot exceed the product of the numbers of line bundles allowed for the individual terms. If the Levi of a stabilizer contains a $\mathrm{GL}$ factor, there are generally infinitely many algebraic characters, so (9.16) alone does not justify claiming that arbitrary mixed ACs have only finitely many choices of markings. This count cannot be applied directly unless all terms are separately proved admissible. The counterexamples in the four types deliberately use rectangular orbits that avoid this problem.
* Construction (9.38) gives weak AC and explicitly requires a one-dimensional extension for a single GL factor and (9.34). Counting Thm 2.20 and Construction Thm 2.3 describe parameters and representations. Neither gives an induction rule for equivariant bundles in the arbitrary mixed case. Thus one cannot directly promote the sufficient condition for the good-parity part to injectivity of strong AC in the arbitrary mixed case, nor can one automatically propagate a residual strong AC collision through induction.

## Verification details for the orthogonal family with compact residual group

For $O(n+k,k)$ above, $c_2=0$ in (9.34), so every $k>0$ is in range. The unique signed diagram, listed by lengths one, two and three, is

$$
  \big((n-k)_+,0\big),\qquad
  \big((k-n)_+/2,(k-n)_+/2\big),\qquad
  \big(\min(n,k),0\big),\qquad t_+=\max(t,0).
$$

* When $k<n$, the truncation in (9.36) must be $(n-k,0)$. The Levi of the stabilizer has factors $\mathrm O(n-k,\mathbb C)$ and $\mathrm O(k,\mathbb C)$ for lengths one and three respectively, which can independently detect the determinants on the two sides.
* When $k=n$, the defect is zero and only rows of length three starting with a positive sign remain, so only the determinant on the negative side is detected.
* When $k>n$, the defect is a positive even number. Among the rows of length two, $(k-n)/2$ start with each of the positive and negative signs, and there are also $n$ rows of length three starting with a positive sign. By (9.6)–(9.8) and §9.3, the new Levi factor of the stabilizer is $\mathrm{GL}_{(k-n)/2}(\mathbb C)$, which is connected, so both component characters with values in $\{\pm1\}$ are trivial here. The algebraic character of any initial line bundle on this factor may be nontrivial, but it is constant along the entire twisting orbit. Together with the fact that rows of length three starting with a positive sign detect only the determinant on the negative side, this shows that the determinant on the positive side fixes strong AC. On the other hand, it changes the GL sign bit of the inducing parameter and hence changes the representation.

The “initial line bundle” here comes from the weak cycle formula of Prop 9.5 and positivity in §8.1. Tensoring this line bundle with component characters gives the entire twisting orbit. Formula (9.17) is needed only to check the restrictions of the characters to the individual stabilizers. This step does not identify a general mixed equivariant line bundle with an admissible line in (9.16). The two compact residual representations are given by Thm 5.3(b), the zero orbit and the stabilizer $\mathrm O(n,\mathbb C)$, and the two GL representations are given by Counting Thm 2.12. The component characters can be checked by restriction to the maximal compact subgroup $\mathrm O(k)\times\mathrm O(n)$ of the Levi, with $\mathrm O(k)$ occurring once in each of the positive and negative spaces. Thus the component bits $(a,b)$ act on the character bits of GL and the compact residual group by $(a+b,a)$, with addition modulo two. This is a bijection. Thm 2.3 ensures that they run through exactly the entire packet.

The general necessary condition is that for every representation, the stabilizer of its strong cycle under twisting coincide with the stabilizer of the representation. Equivariance automatically gives one inclusion. If any two representations with the same weak cycle differ by an allowed twist, equality of stabilizers is also sufficient. If a weak cycle fiber contains several twisting orbits, one must also prove disjointness between the orbits. Checking stabilizers alone does not suffice.

In Lean, `MixedACTwist.lean` proves the stabilizer criterion, the dual inputs for this family, the BV shape, the signature, weak induction, the Levi bits, one-sided twisting and the exact bound for orbit injectivity. The external inputs of `Compact.packet_iff` are a bijection between the parameters and the packet, the line bundle interpretation of the twisting orbit and the fact that distinct restrictions give distinct line bundles. It does not require embedding the entire space of marked cycles into the space of all strong cycles. It suffices to distinguish distinct restrictions on this single twisting orbit.
