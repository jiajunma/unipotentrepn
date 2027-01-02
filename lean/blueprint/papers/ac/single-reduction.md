# The maximal quotient by one rectangular reduction

[AC companion](README.md) · [#534](https://github.com/jiajunma/unipotentrepn/issues/534) · [#457](https://github.com/jiajunma/unipotentrepn/issues/457) · [JAMS 4.6 and 5.3](https://doi.org/10.1090/jams/1082) · [Full-chain version](isometry-chain.md) · [All signed witnesses](witness.md)

For a **good** dual partition of any of the six types put $G$ equal to the full complex isometry group, $\mathfrak g=\operatorname{Lie}G$ and $B=U(\mathfrak g)/I_\lambda$. Here $I_\lambda$ is the greatest proper $G$-stable two-sided ideal over the full invariant character at the half-neutral parameter [Z1](trace.md#z1-central-projection-and-the-correct-ideal). Let $\mathcal O$ be the orbit given by the dual **column rule**. We prove simultaneously in the number of positive dual rows that
$$
 \begin{aligned}
    V(\operatorname{gr} I_\lambda)&=\overline{\mathcal O},\\
    (\operatorname{gr} I_\lambda)_e&=I(\overline{\mathcal O})_e
                                  &&(e\in\mathcal O).
 \end{aligned}
 \tag{SR}
$$
Both ideals in the second line are localized in the ambient polynomial ring. This gives the equations in directions transverse to the orbit as well. During the induction we also obtain the strict quotient in [OQ1](coupled.md#oq1-a-reduction-at-the-smaller-maximal-ideal). The hypotheses at a shorter list are just (SR). No simple pair module, signed choice, oscillator occurrence or real globalization enters this proof.

## SR1. The step and its classical equations

At the empty list the valid types have space of dimension zero or an orthogonal line. Then $U=\mathbf C$ and both conclusions hold. For starred groups use the same complex forms as in $C,D$ at every step. The induction is over all the resulting complex lists, even if a particular real form admits no painting. A nonempty list starting with $a$ passes to its tail. Write primes for data of the tail and let $W,V$ be the original and smaller defining spaces of dimensions $N,n$. Use the [dimension offsets and column check H2](histories.md#h2-checking-the-shapes). If the target has ranks $r_j$ with $r_0=N$, then
$$
    d=n-r_1\in\{0,1\},\qquad
    r'_j=r_{j+1}\quad(j\ge1),\qquad
    d=1\ \Longrightarrow\ N+r_2=2r_1 .
$$
For excess one the first two dual rows agree, the target form is alternating and the source form is symmetric. The equal-pair check in $C$ thus also applies to the **complex** data of $C^*$. A lone $[1]$ of type $C$ has $N=n=0$ and still makes a step. A lone even row of type $M$ has $n=1$ and the source Lie algebra is zero.

Use all of $E=\operatorname{Hom}(W,V)$, with alternating form $\omega(f,b)=\operatorname{tr}(f^*b)$, and its Weyl algebra with $[f,b]=\omega(f,b)$. Set
$$
 \begin{gathered}
 x=f^*f,\quad y=ff^*,\qquad
 A=\mathcal W(E)\otimes B',\quad
 j(Y)=\mu'(Y)\otimes1+1\otimes Y,\qquad
 Q=A/Aj(\mathfrak g'),\\
 R=\operatorname{gr}A=\mathbf C[E]\otimes\operatorname{gr}B',\qquad
 C=R/(z-y/2).
 \end{gathered}
 \tag{SR1}
$$
The denominator defining $Q$ is a **left ideal**. Use degree one on $E$ and degree two on PBW letters of $B'$. The variable $z$ of the latter uses trace duality. The commuting quadratic maps $\mu,\mu'$ have symbols $x/2,-y/2$ by [O1](oscillator.md#o1-the-algebra-on-which-to-compare-operators), in either order of the forms. Since the trace form on the skew algebra is nondegenerate, the list in the definition of $C$ consists of the symbols of $j(Y)$ for a basis of $\mathfrak g'$. There is always a surjection $C\to\operatorname{gr}Q$ of $R$-modules.

Assume (SR) for $B'$. The closed points of $C$ have $z=y/2\in\overline{\mathcal O'}$. By [J1](regular.md#j1-rank-transport-on-points) all have $x/2\in\overline{\mathcal O}$. A nonzero scalar preserves all power ranks. For **each** $e\in\mathcal O$, equip $W/\ker e$ with the form pulled back by $2e$ as in [T1](doubling.md#t1-a-point-of-the-joint-space), embed it isometrically into $V$ and compose with the quotient map. This gives a point with $x/2=e$. At *every* point over $e$ we have $z\in\mathcal O'$ and $\operatorname{im}f$ is nondegenerate of codimension $d$.

## SR2. The unit survives the left ideal

Use the free left $A$-modules $A\otimes\bigwedge^i\mathfrak g'$ for $i=2,1,0$. Put each exterior generator in total degree $2i$ and use maps
$$
 \begin{aligned}
 \partial_1(b\otimes Y)&=b j(Y),\\
 \partial_2(b\otimes Y\wedge Z)
       &=b j(Y)\otimes Z-b j(Z)\otimes Y-b\otimes[Y,Z].
 \end{aligned}
$$
The composite is zero by $[j(Y),j(Z)]=j([Y,Z])$. The bracket term is two steps lower, so the symbol complex has the Koszul differentials for $z-y/2$. This is the ordinary three-term complex for the entire $\mathfrak g'$. It uses no compact quotient.

Fix a joint point above the outside top and use
[I176](coordinate-derivations.md). By K1 the derivative
in $f$ of $b=z-y/2$ is onto, including at excess one.
Choose a square invertible minor at this point. In the
localized symbol ring invert that minor to dualize
the chosen partial derivatives on $f$, killing the
second tensor factor. The resulting derivations take
$b_i$ to the unit coordinate columns. By I172–173
multiplication by each $b_i$ is injective modulo earlier
entries and every first symbol relation is a sum of pair
relations. This is valid for arbitrary nilpotents in
the smaller ring.

**Alternative via (SR2).** Fix any joint closed point above the target top. The derivative of $f\mapsto y/2$ is onto. Indeed by [K1](strictness.md#k1-why-excess-one-is-allowed) the only missing block would be a skew endomorphism of the orthogonal complement of the image, and a symmetric line has none. Choose linear coordinates in $E$ completing the differentials of the entries of $y/2$ to a basis, and center them at the point, writing $w$ for these extra coordinates. Write $T$ for the completed local ring of $\operatorname{gr}B'$ at $z$. The completion of $R$ and that of $C$ at this point are
$$
 \widehat R=T[[b,w]],\qquad b=z-y/2,\qquad
 \widehat C=T[[w]] .
 \tag{SR2}
$$
To see this first use the original matrix coordinates centered at $f$. At each finite order, taking coefficients modulo the complementary power of the maximal ideal in the second factor gives precisely the truncated series with coefficients there. Passing to the limit gives a power series ring over $T$. Replace the matrix coordinates by the centered entries of $y/2$ and $w$. Invert the linear term once and solve in each next homogeneous degree [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection). Finally translate those entries by the centered $z$ in the maximal ideal of $T$ and change sign.

Every first relation $\sum b_i m_i=0$ in this completed ring is a sum of pair relations. Reduce modulo all but the last $b_i$. Multiplication by the last variable is injective, so its coefficient is in the ideal generated by the earlier ones. Subtract pair relations to clear it, then induct on the number of variables with the last one among the coefficients. The empty list has no first term. This works even over a nonreduced $T$. Completion is exact on the finite modules in question and detects zero by reduction to the residue field [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection). Thus the localized symbol complex is exact in degree one.

Apply [K3](strictness.md#k3-a-filtered-cokernel-lemma) with the complement of the point's maximal ideal in $R$. The filtered left action lifts every polynomial operator used there. We get
$$
             C_{(f,z)}\ \simeq\ (\operatorname{gr}Q)_{(f,z)}.
 \tag{SR3}
$$
One such point suffices to see that $Q\ne0$, since evaluation of $1$ in its classical local ring is nonzero. The generator $[1]$ of $Q$ therefore survives. In particular the calculation does not assume properness of a quantum ideal. Only the symbols have been localized.

## SR3. Generation in paired degrees

Take $D=Q^{G'}$. The action of the matrix group $G'$ on $B'$ is conjugation. Every filtration step is finite dimensional and algebraic. Exact invariants in each step follow by averaging on the compact form [C2](compact.md#c2-compact-coefficients-multiplicities-and-the-levi). Equivalently use orthogonal complements in sums of tensors of the defining spaces in unitary coordinates. These spaces surject onto the relevant steps and their symbols. The compact and complex fixed spaces agree by differentiating, complexifying and including a reflection in the orthogonal case.

An invariant class has an invariant lift in $A$ of the same level. Such lifts commute with $j(\mathfrak g')$ by differentiating, hence right multiplication by them preserves the left ideal. Changing a lift by an element of the left ideal acts by zero on the right of every class. Thus $D$ is a filtered algebra acting on the right of $Q$, with unit $[1]$. Its associated graded is the algebra $(\operatorname{gr}Q)^{G'}$ with multiplication induced by invariant lifts. Indeed $\operatorname{gr}Q$ is a quotient of the commutative ring $R$ by a graded ideal, and the leading product of two invariant lifts is their product there, including a possible zero symbol.

There are graded surjections
$$
  \mathbf C[E]^{G'}\longrightarrow C^{G'}
      \longrightarrow\operatorname{gr} D.
$$
Before taking invariants the first is onto since $z$ generates $\operatorname{gr} B'$ and is eliminated by $z=y/2$. By the [tensor calculation in OC2](isometry-chain.md#oc2-central-action-and-invariant-generation) the left side is generated by entries of $x$. Indeed pair two $V$-indices, leaving just the two $W$-indices, and pass to the symmetric average. This uses the **full** orthogonal group. Hence every generator has degree two and every odd piece vanishes. The images of $\mu(\mathfrak g)$ lift all degree-two generators by the trace formula. For $b\in F_{2j+1}D=F_{2j}D$ take a degree-$j$ polynomial in them for its top symbol, lift by a word of length at most $j$, subtract and repeat one pair of degrees lower. With the constants as the initial step this proves
$$
    \mu(U_{\le j}(\mathfrak g))= F_{2j}D=F_{2j+1}D .
 \tag{SR4}
$$

## SR4. Central action, quotient and support

For $c\in U(\mathfrak g)^G$ take $c'\in U(\mathfrak g')^{G'}$ with $\mu(c)=\mu'(c')$ in the Weyl algebra. The existence, evaluation $\chi_{\lambda'}(c')=\chi_\lambda(c)$ and antipode identity $S(c')=c'$ follow from the purely polynomial [O3–O5](oscillator.md#o3-the-intersection-in-the-weyl-algebra). In $Q$,
$$
        [\mu'(Y_1)\cdots\mu'(Y_j)]
          =[\,1\otimes(-Y_j)\cdots(-Y_1)\,] .
$$
Move the **rightmost** letter using $j(Y_j)$, commute the replacement through the remaining Weyl operators and iterate. Thus $c$ acts on the unit by $\chi_\lambda(c)$. The map in (SR4) is a unital algebra map, so this is its scalar value in $D$. Its kernel is proper by SR2 and is $G$-stable by equivariance. Consequently [Z1](trace.md#z1-central-projection-and-the-correct-ideal) puts the kernel inside $I_\lambda$. We obtain the strict maps
$$
    U(\mathfrak g)\ \twoheadrightarrow\ D\ \twoheadrightarrow\ B,
       \qquad
    C^{G'}\ \twoheadrightarrow\ \operatorname{gr} D\
                \twoheadrightarrow\ \operatorname{gr} B .
 \tag{SR5}
$$
Use the ordinary quotient PBW filtration on $B$. For strictness of the second map use (SR4) and this definition. In the graded sequence we double PBW degrees. The outside polynomial variables have image $x/2$ in $C^{G'}$ and give the ordinary PBW symbols after the composite.

Every polynomial vanishing on $\overline{\mathcal O}$ maps to a nilpotent in $C$ by SR1 and the polynomial Nullstellensatz. It thus maps to a nilpotent in $\operatorname{gr} B$. Conversely [L5](order.md#l5-conclusion-and-numerical-checks) at the **diagram** in SR1 gives $\dim V(\operatorname{gr} I_\lambda)\ge\dim\mathcal O$. This lower estimate concerns every proper stable quotient over the character. In particular it takes no ideal-to-orbit equality as input. The finite union of the smaller strata has strictly smaller dimension [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum). Hence the variety meets $\mathcal O$. Stability under the full group gives the entire orbit and its closure, including both components in very even type. This proves the first line of (SR).

## SR5. Recovering the local ideal

Use the **second** line of (SR) for $B'$.
By SR1, over every outside top point the smaller
matrix is on its top. By [I175–177](coordinate-derivations.md)
the reduced smaller orbit ideal in its local ring has
generators with independent differentials. The smaller
PBW ideal agrees there by induction. Eliminate $z$
by substituting $y/2$ for $z$. The generators still
have independent differentials at the joint point by
K1. I174 proves the resulting local quotient reduced
by killing one complementary coordinate at a time and
using injectivity and Nakayama backwards.

**Alternative via the orbit chart.** At every joint closed point over the top, $T$ in (SR2) is the completion of the reduced orbit ring of $\mathcal O'$ at $z$. This is a power series ring. Here are details to avoid a general theorem about completions of reduced rings.

Choose a linear complement of the infinitesimal centralizer in $\mathfrak g'$ and conjugate $z$ by Cayley matrices of parameters in this complement. The derivative on the complement is injective. Project the result onto the same number of ambient coordinates with invertible derivative. Inverting their series shows that these parameters are in the image of the completed orbit ring. Conversely a deformation of $z$ over a finite local algebra satisfying the orbit equations has exactly the split ranks of $z$. The determining minors stay units and larger ones vanish. The ungraded chain argument of [Y2](minors.md#y2-why-exact-ranks-over-the-ring-suffice) gives a conjugating isometry. Here each square root of a unit exists already over the finite local algebra, by the finite binomial expansion from a square root of its residue. The residue isometry centralizes $z$, so compose on the right with its constant inverse to reduce the transporter to the identity. In Cayley coordinates factor this isometry as a complementary Cayley factor times a centralizing one. The product in those coordinates has linear part addition on the two complementary spaces, so it has a unique inverse by successive degrees. The orbit deformation is therefore in our chart. Apply this to the universal point in each finite truncation of the completed orbit ring. The chart map is injective on functions by separatedness, proving the assertion.

**For either proof.** Fix $e\in\mathcal O$. Multiply one nonvanishing maximal minor of each positive-rank power of $e$, viewed as a polynomial $q$ of the outside matrix. Use $1$ if no power is required. In $C$ evaluate $q$ at $x/2$. At every closed point with $q\ne0$ all power ranks are exact, so the joint local ring is reduced by the preceding calculation. Hence $C[1/q]$ is reduced. Indeed a nonzero nilpotent would remain nonzero at a maximal ideal containing its annihilator. Moreover (SR3) is an isomorphism everywhere on this open since its kernel is finite and vanishes at every such maximal ideal.

The image in $C[1/q]$ of every polynomial vanishing on $\overline{\mathcal O}$ is now zero. Since $C^{G'}[1/q]$ embeds there by exact localization, the polynomial dies in both graded quotients of (SR5) after inverting $q$. In the reverse direction the first line of (SR) puts $\operatorname{gr}I_\lambda$ inside $I(\overline{\mathcal O})$. Together with generation by the outside variables this even gives
$$
 C^{G'}[1/q]\ \simeq\ (\operatorname{gr}D)[1/q]\
 \simeq\ (\operatorname{gr}B)[1/q]\
 \simeq\ \mathbf C[\overline{\mathcal O}][1/q] .
$$
Localize at $e$ to finish the induction. It permits arbitrary extra structure on the boundary before localization.

For a port first prove (SR3) with the leading equations and derivative as data, using [AC38](../VERIFICATION.md) for the filtered comparison. Prove (SR4) independently, retaining the conditional requirement $[1]\ne0$ for the proper ideal in (SR5). Combine them before invoking the lower dimension estimate. Suggested declarations in `BMSZ.AC.SingleReduction` are `local_symbol`, `one_step_strict` and `good_variety_and_top_reduced`. Use (SR5) directly to start the simple module construction of [OQ2](coupled.md#oq2-simple-equivariant-recovery), and the local ideal equality to start the half-trace calculation [OF1](half-trace.md#of1-equations-on-the-compact-slice).
