# Real parabolic induction in type A

[AC companion](README.md) · [#406](https://github.com/jiajunma/unipotentrepn/issues/406) · [#405](https://github.com/jiajunma/unipotentrepn/issues/405) · [#17](https://github.com/jiajunma/unipotentrepn/issues/17) · [Counting v4 §§2.4–2.5 and §7](https://arxiv.org/abs/2205.05266v4) · [JAMS §12.2](https://doi.org/10.1090/jams/1082)

We give one calculation on the four [matrix pairs of A1](linear.md#a1-the-four-matrix-pairs). A flag of any length costs one parameter. All inducing factors may be infinite dimensional. In particular one can compute the cycle of the actual unitary induction in (7.16) directly once the two input cycles are known. The argument also explains why distinct single signed inputs give disjoint outputs even though one input can have several outputs.

## AI1. The formula on rows

Use normalized induction for a real flag parabolic. In a linear group take an arbitrary flag over the defining division algebra. In a unitary group take an arbitrary totally isotropic flag and the given sheet when required. Call the compact complexification of the Levi $H$. Give the Levi a finite-length pair module $M$, with symbol support bounded by a product of nilpotent closures as follows. In a complex linear factor regarded as real use the same bound in both complexification factors. For a quaternionic linear group count **complex** dimensions throughout. The formula applies to the compact-finite vectors of the corresponding normalized smooth induction whenever given such a realization of the input.

* In a linear group let $b^h_i$ be the nonincreasing **rows** of each block bound $h$, padded by zeros. The target rows are $d_i=\sum_h b^h_i$.
* In a unitary group let $a_i$ be the residual rows, $b^h_i$ the rows on each complex linear block, again padded. Then
  $$
        d_i=a_i+2\sum_h b^h_i .
        \tag{6}
  $$
  Include the residual block of size zero if necessary. Each linear block of size $l$ adds $(l,l)$ to the signature.

In both cases the symbol and annihilator supports are bounded by these rows, with two copies in the real group of complex matrices. The top coefficient at any compact-complex orbit of these rows is given by the following rule.

For a target point $x$ use a chain basis as in A2. In the unitary case read the sign of each **generator**, so the label in the [graded chain model](../../../CombUnipotent/Unitary/GradedStrings.lean) is used throughout this chapter. Keep that sign on the residual row $a_i$ if positive and discard a zero row. Call the resulting diagram $E$. The rule is independent of the ordering of equal target rows. Indeed if $d_i=d_{i+1}$ then *every* summand agrees at $i,i+1$ by monotonicity. The discarded part has equal numbers of both signs, so $E$ has the prescribed residual signature. In the other groups there are no signs to read. Use the unique top point up to conjugation on each linear factor. If there is no such point in any required factor, the answer is zero.

Write $y$ for the resulting joint input point, $R_x$ for the diagonal chain subgroup of $K_x$, and $\pi_x$ for the retraction of [R2](stabilizer.md#r2-why-the-diagonal-subgroup-suffices). In this situation it keeps the constant diagonal maps on multiplicity spaces for equal lengths and preserves the determinant sheet. The weight, unipotent and compact arguments of R2 apply verbatim with the forms and gradings of A2. Define $h_x:R_x\to H_y$ by the primary-space decomposition in AI4. Then
$$
 C^K_x(\operatorname{Ind} M)=
          \pi_x^* h_x^* C^H_y(M).
 \tag{7}
$$
In particular **the weak coefficient is the input coefficient**, including zero for a strict input bound. There is no sum over orderings. The class on the right is the sum on all ideal layers, with the actual compact action of each linear factor. The map is well defined up to conjugation by the input stabilizer after $y$ is fixed. For a tensor product of inputs the class on the product orbit is the external tensor product. Indeed filter by the sum degrees to obtain the tensor of the symbols, then use the two ideal filtrations one after the other. Their refinements compute the class by [B4–B5](cycles.md).

## AI2. The parabolic, its differential and the family

We verify the data for [C3–C7](compact.md#c3-compact-finite-normalized-sections), including the change when there is more than one nonzero Levi symbol. Use the real compact group for the fixed positive definite Hermitian norm. For a linear flag take an adapted orthonormal basis, in quaternionic pairs when necessary. On a unitary space use $S$ as in A1. An orthonormal basis of a totally isotropic plane $D$ pairs perfectly for the signature form with its $S$-image, and $D$ and $SD$ are perpendicular in the positive metric. Split $D$ along the flag by positive orthogonal complements into $D_h$. Extend the basis by $SD_h$ and an adapted signed basis of the perpendicular remainder $V_0$. This proves compact transitivity and identifies the compact stabilizer with the compact Levi. Its matrix complexification in the unitary case is
$$
  \prod_h\mathrm{GL}(D_h)\ \times\
                 \mathrm{GL}(V_{0,+})\times\mathrm{GL}(V_{0,-}).
$$
The first factors act also on $SD_h$ by transport with $S$. On the real Levi the opposite actions are inverse adjoints. Thus its determinant is $\det(g_0)\prod_h\det(g_h)/\overline{\det(g_h)}$. For the double cover use
$$
 z=z_0\prod_h\det(g_h)/|\det(g_h)| ,
 \qquad z_0^2=\det(g_0).
 \tag{8}
$$
This is a group identification, including at $V_0=0$. Over the compact complexification the product in (8) is $\prod_h\det(g_h)$. The radical is lifted on the sheet $z=1$.

Choose distinct decreasing positive real numbers $\alpha_h$. Take $A$ scalar $\alpha_h$ on each successive block. For unitary groups take zero on $V_0$ and $-\alpha_h$ on $SD_h$. For a complex linear group regarded as real take the pair $(A,-A)$ in the embedding of A1. This matrix is in the real noncompact Lie space. Its centralizer in $K$ is precisely $H$, and the nonnegative part of $\operatorname{ad}A$ is the real parabolic after complexification. In the second matrix factor the opposite flag is used. Cartan involution interchanges positive and negative spaces. Adding the Cartan transform of a negative component to it gives the Lie splitting of C1. The trace pairing restricts to the chosen pairings on the Levi, including the **sum** on the two blocks $D_h,SD_h$. Thus the inclusion of its noncompact part is the trace-dual inclusion used for the symbol.

Use the normalization $D_P=|\det(\operatorname{Ad}|_{\mathfrak n_{\mathbf R}})|^{1/2}$ and twist by the character with differential $z'\operatorname{tr}(A\,\cdot\,)$, with $z'$ the twisting variable, independent of (8). On a real block use $|\det|^{z'\alpha_h}$, on a quaternionic block the same expression with the complex determinant, and on a complex block $|\det_{\mathbf C}|^{2z'\alpha_h}$. The two copies in the complexification give the last exponent. These characters are trivial on the compact Levi. The proof with jets in [W3](witness.md#w3-induction-on-an-algebraic-module-without-a-globalization) applies with $\tau_{z'}=dM+\rho_{\mathfrak n}+z'\operatorname{tr}(A\,\cdot\,)$ extended across the radical by zero. The extra scalar terms are invariant and vanish on $\mathfrak h$. This constructs normalized induction on pair modules alone. For the given smooth realization compact restriction and differentiation are exactly those of C3–C4, by the transitivity and Lie splitting above.

Take a good $H$-filtration generated by a finite compact span using **all** Levi Lie letters. Every isotype is finite by A2–A3 on the product. In the differentiation of C4 all the Levi letters now act at filtration degree at most one. Compact directions have symbol zero. With $s=t z'$ the symbol is therefore
$$
      X=\operatorname{Ad}(k)(s A+y),\qquad
      k\in K,\quad y\in\mathfrak p_{\rm Levi}
 \tag{9}
$$
on $\operatorname{gr}M$. All linear block symbols are retained. In a complex linear block with two matrix entries use $(y_h,-y_h)$ in the fixed bases, and on a unitary opposite block use $-S y_h S^{-1}$.

For $s\ne0$ this family has the finiteness and fibre description of C5. To verify it, on the first matrix in (9) let the distinct scalar entries of $A$ be $\beta$. Use a polynomial in $X/s$ congruent to $\beta$ modulo $(T-\beta)^m$ for each entry, where $m$ is at least the total matrix size and positive. Such a polynomial is obtained by the Euclidean algorithm. It gives the semisimple matrix $Q=\operatorname{Ad}(k)A$ even for nonzero nilpotent $y$. For the symmetric list with grading use the odd part, which satisfies the same congruences. The orbit of $A$ is closed. Its equations are the square-free polynomial with those roots and the multiplicities by traces of the corresponding projectors. In the graded case the opposite eigenspaces are interchanged by $S$ and the zero space has the forced two dimensions. In the self-adjoint case the eigenspaces are mutually perpendicular and nondegenerate. These observations give transport by $K$ and identify the stabilizer on matrices over rings with $H$. They also give local sections by bases on projector minors, using the Gram and root procedure of A2 when needed.

The inverse over $Q$ subtracts $sQ$ and transports back by these sections. Over each chart the conditions that the transported matrix lie in the reduced Levi bound are closed and agree under $H$. Regular sections and their fibres descend by the same equalizer as C5. More explicitly, after the finite free root extension the module is the ordinary pullback of the Levi module tensored with the chart ring. Freeness makes equality of the two pullbacks sufficient for descent. Evaluation at a point gives the Levi fibre with its transported action. This proves the assertions on each reduced layer and on the whole module by exact averaging and a finite ideal filtration.

Now use C6 with A3 for the auxiliary module at $z'=0$. Its full compact lattices, finite generation over the local ring and covariance were the only inputs to the descending-chain argument. The finite-multiplicity assertion follows here from $\operatorname{Hom}_H(\tau,M)$ for each compact test $\tau$. Thus C7 applies. In particular the normalized induction is finite length. The equivariant symbol class equals specialization in $s$ of (9) with the Levi module on its fibres. The necessary finite-orbit condition at $s=0$ follows from AI3 and A2.

## AI3. All the required equations at zero

Index the primary spaces by $\beta$ as in AI2. Their prescribed decreasing rows $l_i^\beta$ are the $b_i^h$ on a linear block, and in the unitary case also $b_i^h$ on the opposite block and $a_i$ at zero. Omit empty spaces. Put $c_j^\beta=\#\{i:l_i^\beta\ge j\}$. Then
$$
 d_i=\sum_\beta l_i^\beta,\qquad
      c(d)=\operatorname{sort}\left(\coprod_\beta c^\beta\right)
$$
where $c(d)$ denotes the column list. Indeed the number of columns at least $i$ is $d_i$.

Take the reduced closure of the family (9) with the entire reduced Levi bound for $y$. On its dense open, for every family of nonnegative integers $t_\beta$,
$$
 \operatorname{rank}\left(\prod_\beta (X-s\beta)^{t_\beta}\right)
        \le\sum_\beta\sum_i (l_i^\beta-t_\beta)_+ .
 \tag{10}
$$
On a primary space all the other factors are invertible. Thus (10) holds by the input rank tests and the resulting upper minors vanish on the closure as ring identities. For each $j$ select the first $j$ columns in the sorted union, using an order preserving successive indices within each original list. Take $t_\beta$ to be the number selected there. The right side is the sum of the unselected columns, exactly $\operatorname{rank}x^j$ on the target shape. The last test gives nilpotence, including all larger powers. At zero the polynomial on the left becomes $X^j$. This proves the shape bound on the special algebra itself and thus the symbol bound by C7 and A2. This is sufficient for AI4. For the general annihilator bound apply A4 as well. With the scalar action in AI6 the shorter proof [AM4](type-a-minors.md#am4-detection-with-only-a-symbol-bound) applies directly. Even in the graded case the individual polynomials used for odd $j$ need not preserve either sign.

For a quaternionic group a block with odd column height has no point at its top. The same odd height occurs in the merged list so there is no target top. In all other cases where a target top is available the next calculation gives a point of the prescribed shape on every primary space.

## AI4. One path and its diagonal action

At a fixed compact-complex top $x$, replace a chain of length $d_i$ by the free module in the power basis of
$$
   \mathbf C[s,T]\big/\left(\prod_\beta (T-s\beta)^{l_i^\beta}\right),
 \tag{11}
$$
with operator multiplication by $T$. At zero this is the chosen chain. In the unitary case the polynomial is $T^{a_i}\prod_h(T^2-s^2\alpha_h^2)^{b_i^h}$, so the generator grading extends by parity of powers and the operator is odd. At a nonzero value the Chinese remainder isomorphism gives one chain of length $l_i^\beta$ for $T-s\beta$ at each nonempty primary. Opposite blocks are exchanged by the grading. The generator projected to the zero primary keeps its sign, since the projector commutes with the grading. These are precisely the rows of $E$.

In a self-adjoint slice use the coefficient of $T^{d_i-1}$ in the reduced product $f(T)g(T)$ as the form on (11), multiplied by the fixed primitive form on the multiplicity space. This works simultaneously on all equal-length chains because all the exponents in (11) agree for those chains. The reverse diagonal is one on the chain part and the entries preceding it are zero, so the form is perfect. Multiplication by $T$ is self-adjoint. Its Gram operator $C_s$ relative to the constant model satisfies $(C_s-1)T^j\in\langle 1,\ldots,T^{j-1}\rangle$ in the fixed power basis. Conjugate multiplication by $C_s^{1/2}$ to return to the constant form, using the finite binomial polynomial. This is correct since $C_s$ is self-adjoint for the model and the deformed pairing is the model applied after $C_s^{1/2}$ on both sides. On a real group of complex matrices just adjoin the negative of the path in the second matrix factor.

The resulting polynomial path $X(s)$ lies in the slice and is centralized by $R_x$. For $s\ne0$ its description by primary spaces and the compact transports in AI2 give (9) with the prescribed joint top. Choose $k_1\in K$ so that $X(1)=\operatorname{Ad}(k_1)(A+y)$. Then set
$$
 h_x(r)=k_1^{-1}r k_1.
$$
It lies in $H_y$ by uniqueness of the semisimple part. This describes (7) without any basis choice inside the multiplicity spaces. Concretely on each nonempty primary it acts on that chain's primitive vectors by the original multiplicity action. If several target lengths give the same primary length their actions are combined by direct sum. For self-adjoint blocks the primitive pairings acquire nonzero constant factors. For example the orthogonal primary summands are perfect by self-adjointness and coprimality, and their primitive forms are nonzero multiples of the original one by the tensor formula. Changing basis by a scalar square root on each summand makes these identifications isometric without changing the action. In the unitary cover keep the same **total** sheet. The residual sheet is computed by (8), so on the compact complexification it is divided by the determinants on the positive primary spaces.

Let $\lambda(z)$ act by $z^{d_i-1-2j}$ on power $j$ in the fixed chains. The Gram corrections respect this scaling. Indeed a coefficient in (11) sending $T^{d_i}$ to $T^j$ is a constant times $s^{d_i-j}$, and the coefficient at $T^{d_i-1}$ on reducing $T^{d_i-1+k}$ is a constant times $s^k$. It follows that $C_{z^2}=\operatorname{Ad}(\lambda(z))C_1$ and
$$
      X(z^2)=z^2\operatorname{Ad}(\lambda(z))X(1).
$$
The cocharacter commutes with $R_x$, also after a lifted square in the cover. This verifies the comparison over the generic field used in [Y7](minors.md#y7-comparing-the-actual-representations).

We spell out the last specialization. The rank equations (10) are exact around the top after inverting a lower minor for every power. By [Y2](minors.md#y2-why-exact-ranks-over-the-ring-suffice) the central algebra there is a quotient of the reduced orbit ring. The path (11) and its translates meet every closed point, so this quotient is the whole orbit ring. Work on each reduced layer of $\operatorname{gr}M$. A finite equivariant lattice inside the corresponding module on $s\ne0$ is killed by the ideal of the family and has regular parameter $s$. Its central quotient over the reduced orbit is locally free by translation. Lift a basis and divide relations by $s$ as in [Y6](minors.md#y6-enlarging-the-lattice-and-lifting-a-basis) to prove local freeness before restriction to the path. On that path compare generic and special traces for each $r\in R_x$. The generic trace is the trace on the input fibre pulled back along $h_x$, by the scaling just proved and homogeneity of the layer. Thus the central fibre has this class by R2. Sum the layer classes and apply S1–S2 to the specialization of AI2. This proves (7), including when the original support misses the joint top or the module is zero. The empty parabolic flag uses identity induction.

## AI5. Column insertion and the signed tests

First take one complex linear block of size $\kappa>0$ with zero symbol and a residual unitary diagram $E$. Its linear rows are $\kappa$ ones. Thus (6) lengthens the $\kappa$ longest rows by two, padding by zeros. In columns this inserts $\kappa,\kappa$. Let $c'$ be the residual columns. Put $q=\#\{j:c'_j>\kappa\}$ and $b=\kappa-c'_{q+1}$, with missing heights zero. For the sign counts $F_j$ at length $j$ the possible outputs are
$$
 \begin{aligned}
 F_j&=E_j &&(j<q),&
 F_q&=E_q-W &&(q>0),\\
 F_{q+1}&=0,&
 F_{q+2}&=W,&
 F_{j+2}&=E_j &&(j>q).
 \end{aligned}
 \tag{12}
$$
Use positive input lengths only. Choose $W=(u,v)$ of total $b$ and $W\le E_q$ componentwise if $q>0$. For $q=0$ take all such pairs without the upper constraint. Indeed all rows longer than $q$ must be selected, and one may distribute the remaining selections among the equal rows of length $q$. At zero length the two choices of generator impose no signature cost beyond one of each sign. This proves (12), including $b=0$. These are exactly the constructors `new`, `split` and successive `strip` of [Extends](../../../CombUnipotent/Unitary/Extension.lean). The same counts work on kernel ends since all changes of length are even.

For an arbitrary complex linear block with columns $b=(b_1,\ldots,b_l)$, read the heights from last to first and apply (12). Indeed each step adds two to precisely the first $b_i$ rows in a nonincreasing list. The final addition at row $j$ is twice the number of these heights at least $j$, as in (6). A tie at a later step permits an ordering of the tied rows because all preceding summands agree on them. Conversely start with a signed final list, retain the ordering within each tied segment and subtract from the first $b_i$ rows in reverse order of construction. After sorting equal rows this exactly recovers the previous signed diagram by (12). Thus each output has a **unique** path of signed diagrams. In particular the outputs of different residual signed diagrams with the same columns are disjoint. At least one output exists for each given residual diagram by the choice in (12).

Here is also a direct check against [the signed power criterion](../../../CombUnipotent/Unitary/Saturation.lean). Write $P_j(F)$ for the two ranks of $x^j$ restricted to the two **domain** signs. In a length-$d$ chain these count the first $(d-j)_+$ vectors from its generator, so they equal `sig (F.drop j)`. Let $r_i(b)=\sum_{h>i} b_h$. The support over $E$ consists exactly of the diagrams with (6) and
$$
          P_{2i+j}(F)\ \le\ P_j(E)+(r_i(b),r_i(b))\qquad(i,j\ge0).
 \tag{13}
$$
For the forward inequality in row $t$ of linear length $l_t$ use
$$
 (a_t+2l_t-2i-j)_+\le (a_t-j)_++2(l_t-i)_+ .
$$
Count alternating signs on initial segments. If $a_t=0$ the even extra segment contributes equally. Summing gives (13). Conversely fix $j$. Choose $i$ so that the first $j$ residual columns and the first $i$ linear columns twice form a largest initial segment of the merged list. For instance select all linear heights strictly larger than the next residual height, allowing the equality ties to come later. This works also for $j=0$ and beyond the last column. The sums of the two entries in (13) are now equal, so both inequalities are equalities. This uniquely recovers each $P_j(E)$. Their successive differences count the sign at distance $j$ from the **kernel** on all rows of length $>j$. Subtracting the swapped next difference leaves precisely the generator signs at length $j+1$. Hence $E$ is the residual list read from $F$ by AI1. This gives the inverse and the separation without a wavefront comparison.

## AI6. Characters in Counting and examples

For a scalar infinitesimal character on each block, normalized induction takes the multiset union in the ambient Cartan, with the order reversed as necessary in the opposite factor. Here is a verification for these groups. For central $c$ the jet identity of W3 gives $\Psi_F(k,S(c))$ with $S$ here the enveloping antipode. Project $S(c)$ onto its pure Levi term in the order opposite radical, Levi, radical. Every other term has a right radical letter by the $A$-weights and kills the jet. The projected central element is evaluated by the parabolic antipode on $M$ twisted by $\rho_{\mathfrak n}$. On a parameter $\mu$ this means evaluating the Levi central polynomial at $-\mu-\rho_{\mathfrak n}$, by the general linear antipode computation in A5 and the effect of a trace character on a highest weight. The pure projection adds $\rho_{\mathfrak n}$ in the ambient evaluation by the ordered PBW projection of W4. The outer antipode cancels the remaining minus sign. Thus the parameter is precisely $\mu$ in the chosen inclusion. This works for products, for all ties and singularities and regardless of the compact sheet. A scalar twist changes the input parameter by its derivative. It changes (7) only through its compact restriction.

**Counting §2.4.** For real or quaternionic linear groups take the block sizes $\xi_h$ in the order of (2.4), using quaternionic sizes $\xi_h/2$ in the latter case. Take the indicated determinant signs or trivial characters. There is one top orbit of columns $\xi$, with rank one. In the real case put $\epsilon_h=1$ if the corresponding column ends in $d$ and zero otherwise. On the multiplicity space of chains of length $j$ with group $\mathrm O_{m_j}$ the character at the top is
$$
           \det{}^{\sum_{h\le j}\epsilon_h}.
$$
Indeed these chains have exactly one primary vector from each of the first $j$ factors. For quaternionic groups the top character is trivial. The central parameter is $\coprod_h\rho_{\xi_h}$ by the zero differential on each factor. By A6 the induced pair module is simple with the maximal ideal at that parameter. This proves membership and simplicity on the pair side for the indicated induction, also for the trivial zero-dimensional case. A real top character can forget information. For example two equal size-one factors with exponents $(0,0)$ and $(1,1)$ give the same top character on $\mathrm O_1$. [FT1–FT4](fine-types.md) distinguish all the resulting real inductions by operators on a single compact type. [RO1–RO6](real-flags.md) and [RW1–RW4](marked-walks.md) give the matching upper bound. [RL1–RL3](real-linear.md) conclude the smooth classification.

**Complex linear input.** On $\mathrm{GL}_l(\mathbf C)$ as real take normalized induction from trivial blocks of positive sizes $b=(b_1,\ldots,b_m)$ in decreasing order summing to $l$. Each of the two parameters is $\coprod_{j}\rho_{b_j}$. There is one compact-complex orbit over the pair of transposes, with trivial top character and rank one. The same argument gives a simple pair module killed by the required ideal. The [boundary proof LR1–LR2](linear-rigidity.md) gives uniqueness on the complex factor of (7.16) for any partition. In the one-parity case the [two-chain argument in AQ7](quiver.md#aq7-consequences-on-the-algebraic-side) gives a second proof.

**Counting §§2.5 and 7.3.** Give the residual unitary module the parameter from the good rows. Assume (2.6) and (2.7) and use the just constructed complex linear inducing module with $b$ the rows of $\check{\mathcal O}'_b$. The two parameters give two copies of the bad strings, by the Levi inclusion with opposite block and the symmetry of each string. Formula (7) therefore computes the whole top class at the expected transpose bound. It can equally be computed after refining the parabolic by the scalar flag using [the actual induction in stages](blocks.md#f2-inducing-in-stages-on-the-actual-sections). For a residual module with just one signed orbit and one line, every diagram allowed by (13) occurs once. The induced classes from distinct such inputs are distinct by separation. If the set in (13) is a singleton A6 gives simplicity immediately. Even when there are several outputs the weak ranks distinguish the inducing data. When there are several outputs [UB2–UB3](unitary-reduction.md#ub2-all-the-coefficients-before-simplicity) combine this calculation with an independent bound on the number of classes to prove simplicity. The separate exhaustion assertion of Theorem 7.7 and the real wavefront assertion (7.12) are not used for the cycle calculation.

Here are three checks on the calculation.

* At residual dimension zero and one complex scalar block of size $\kappa$ the target rows are $\kappa$ twos. The $\kappa+1$ sign counts occur once each for a line input. The residual group in (8) can still carry the nontrivial sheet.
* At residual rows $(2,2,1)$ with opposite generator signs in the two rows of length two, a block of size one gives $(4,2,1)$. There are two choices of the sign at length four and both return the prescribed residual pair. Two equal initial signs give only one choice.
* At residual rows $(2,1)$ and linear rows $(2,1)$ the target is $(6,3)$. Each positive row keeps its sign. The alternative calculation uses linear columns $(2,1)$, first producing $(4,1)$ and then $(6,3)$. The same output can be computed directly from (11) with both primary lengths positive on each row.

For [#406](https://github.com/jiajunma/unipotentrepn/issues/406) the proposed targets are `BMSZ.AC.TypeA.induced_cycle` and `unitary_insertion`. For a port, isolate (10) as an inequality on lists with the closed-minor consequence, then prove the path for one monic polynomial and use equal-length diagonal equivariance to pass to all rows. The final combinatorial comparison already has [the recovery and separation lemmas](../../../CombUnipotent/Unitary/Many.lean).
