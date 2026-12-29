# Finite matrix-chain orbits and Fourier exchange

[AC companion](README.md) · [#417](https://github.com/jiajunma/unipotentrepn/issues/417) · [#418](https://github.com/jiajunma/unipotentrepn/issues/418) · [#408](https://github.com/jiajunma/unipotentrepn/issues/408) · [JAMS after Theorem 12.5](https://doi.org/10.1090/jams/1082) · [Context on finite-orbit equivariant modules and the Pyasetskii pairing](https://arxiv.org/abs/1806.02428)

This chapter proves the precise orbit and Weyl algebra facts needed for the upper bound. Everything below uses polynomial rings, two filtrations and linear equations for change of basis. In particular we construct the simple module at a nonclosed orbit. An injection from simple modules to orbits alone would not justify the last counting argument.

## X1. The two spaces of arrows

Work over $\mathbf C$. Consider one of the following two spaces $E$ with a group $H$.

1. Fix a split space $V_0=V_+\oplus V_-$ with sign operator $S$. Take the arrows $X_i:V_i\to V_{i-1}$ for $1\le i\le l$, with $H$ the independent general linear groups at $V_+,V_-,V_1,\ldots,V_l$.
2. Take two chains of arrows towards one $V_0$, with separate inner vertices and the same general linear group at the unsplit $V_0$.

The action is change of basis, so $X_i$ becomes $h_{i-1}X_i h_i^{-1}$. For $E^*$ reverse every arrow and use trace pairing. We allow empty spaces and chains. The assertions in this chapter work for arbitrary finite dimensions. Each stabilizer is connected since it consists of the invertible elements in the linear space of endomorphisms respecting the vertices and commuting with the arrows. The same argument applies to $H$. More precisely, any element can be joined to the identity by an affine line in that vector space with finitely many singular parameters removed. There is a central one-parameter subgroup acting by simultaneous dilation of $E$, using the scalar $z^{-i}$ at depth $i$. The opposite dilation works on $E^*$.

There are finitely many orbits. On each chain consider the flag $F_i=\operatorname{im}(X_1\cdots X_i)$ in $V_0$, starting with $F_0=V_0$ and ending with zero after the last vertex. A basis adapted to the flag has vectors belonging to $F_i$ up to specified last depths. Lift each from its last depth along the product and use its successive images for the preceding slots. At depth $j$ the resulting vectors project isomorphically onto $F_j$. Their complement can be taken to be $\ker(X_1\cdots X_j)$. Both parts are subchains. The complementary chain has zero space at the outside vertex. Iterating the construction there gives intervals with identity maps on their nonzero one-dimensional slots. Consequently the flag in $V_0$ and finitely many interval counts suffice. The construction for a fixed flag can use any adapted basis, so a transport between flags extends whenever the recorded interval counts agree.

For the second case two flags $F,G$ are classified up to common change of basis by the dimensions of their intersections. Indeed choose complements
$$
 D_{ij}\subset F_i\cap G_j
 \quad\text{to}\quad F_{i+1}\cap G_j+F_i\cap G_{j+1}.
$$
They span by descending induction and their dimensions telescope by inclusion-exclusion to $\dim V_0$. Thus they split both flags. For the first case take $G=SF$. Choose $D_{ji}=S D_{ij}$ off the diagonal and split the two signs of the diagonal quotients. All these choices are possible by applying the two projectors on the diagonal and choosing one complement per off-diagonal pair. The dimensions with the two diagonal sign counts now give a transport commuting with $S$. This proves finiteness. Transposing all arrows and taking inverse-transpose changes of basis gives finiteness on $E^*$ as well. No classification of diagrams of quivers is needed.

## X2. Orbit charts inside ambient affine charts

Write $m=\dim E$ and let $a$ be a point, with orbit $O=Ha$. Regard $\mathfrak h$ as the full vector space of block endomorphisms of the vertices, respecting the splitting at zero in case 1. The equations for a transporter from $a$ to $b$ are linear in $h$,
$$
       L_b(h)_i=h_{i-1}a_i-b_i h_i=0
 \tag{23}
$$
with the corresponding endpoints in the reversed case. Choose a complement $U$ to $\ker L_a$ and write $d=\dim U$. The map $L_a$ is also the derivative of the action at the identity. Select $d$ ambient coordinates giving a projection $P:E\to\mathbf C^d$ with $P L_a|_U$ invertible.

On a principal open around $a$ solve
$$
           P L_b(1+u)=0,\qquad u\in U.
$$
The solution $u(b)$ is regular by the chosen determinant. Invert the determinants of the components of $h=1+u$ as well. For $b\in O$ the full rank of $L_b$ is $d$, by composing with a transporter. The projected equations therefore imply the full equations. Conversely the full equations with $h$ invertible give $b\in O$.

In fact $u$ and the remaining $m-d$ coordinates $t$ of $L_b(1+u)$ give an ambient open affine chart. Given $u,t$, let $e$ be the vector with $Pe=0$ and remaining entries $t$. Recover the arrows by
$$
         b_i=(h_{i-1}a_i-e_i)h_i^{-1}.
$$
These formulas are inverse on the open sets defined by the finitely many determinants just used. Products and cleared denominators give principal opens. Hence $O$ in this chart is precisely $t=0$ with no extra equations. The charts also give regular local sections to the orbit map. Thus each orbit is locally closed, smooth and irreducible of dimension $d$. Irreducibility follows already from the dense irreducible principal open defining $H$ in its endomorphism space. An orbit is open in its closure by these charts. Its complement there is a finite union of orbits of smaller dimension. The same charts identify the conormal space to $O$ at $a$ with the span of the $dt_i$, where a conormal means a linear form killing $\mathfrak h a$.

## X3. Strong equivariance and finite length

Write $R=\mathbf C[E]$ and $\mathcal W$ for the Weyl algebra of polynomial differential operators. In coordinates $x_i$ its defining commutators are $[\partial_i,x_j]=\delta_{ij}$ and commuting $x$'s and commuting $\partial$'s. Ordered monomials are a basis by the proof of [AH5](hom.md#ah5-the-exact-central-parameter). Write
$$
       v(Y)=-\sum_j (Yx)_j\partial_j,\qquad Y\in\mathfrak h,
$$
for the derivative of $h f(x)=f(h^{-1}x)$. A strongly equivariant module $N$ means a left $\mathcal W$-module with locally rational $H$ action, covariant for the action on $\mathcal W$, and differential $v(Y)$ on vectors. The differential on operators is $[v(Y),-]$ by checking functions and derivatives. Throughout use finitely generated $\mathcal W$-modules.

A Weyl submodule is automatically $H$-stable. Intersect it with any finite invariant span and use infinitesimal stability. For example along a line of group elements through one, Taylor coefficients of the orbit of a vector in the invariant subspace stay there by the linear differential equation for the action, with coefficients from its Lie algebra representation. Rationality makes the identity hold along the line and hence on the whole group. The same argument proves uniqueness of the group action from its differential. All subquotients are again strongly equivariant. The algebra is left Noetherian by the filtration assigning degree one to both $x$ and $\partial$, since its graded algebra is the commutative polynomial ring in $2m$ variables.

Take a finite-dimensional $H$-stable generating span in $N$ and give it degree zero for this filtration, called the Bernstein filtration. The support of the graded module, denoted $\operatorname{Ch} N$, is independent of the good filtration. Indeed two such filtrations are within bounded shifts by lifting generators. If a homogeneous polynomial annihilates one graded module, its lift lowers the expected filtration bound by at least one. A sufficiently high power lowers it for the other as well, giving equality of the radicals in both directions. The same proof works for degree zero on functions and degree one on derivatives, called the order filtration, and on its principal open localizations. For these filtrations the graded action is commutative and the graded modules are finite by choice of generators.

For the Bernstein filtration $v(Y)$ preserves the levels, by equivariance, although its word degree is at most two. Its quadratic symbol vanishes on $\operatorname{Ch}N$. Thus
$$
 \operatorname{Ch}N\ \subseteq\
 Z=\{(a,\xi)\in E\times E^*:\xi(Ya)=0\ \text{for all }Y\in\mathfrak h\}.
 \tag{24}
$$
Over each of the finitely many orbits this is the conormal bundle. Its closure is irreducible of dimension $m$ by X2. For example the fibre at one point and $H$ map onto the bundle, and the charts have $d$ base and $m-d$ free fibre coordinates. The closures are distinct by the projections to the orbit closures. They are the irreducible components, since a proper inclusion between them would lower dimension.

We record an elementary length argument. For the above $N$ the dimension of the filtration through $j$ is $O((1+j)^m)$. Indeed (24) bounds the dimension of the commutative support. For the exact growth argument normalize the reduced homogeneous coordinate algebra by [the linear homogeneous normalization of P3–P4](annihilator.md#p3-dimensions-and-the-maximal-stratum), or proceed as follows. If there is a nonzero homogeneous relation among the coordinates, choose a vector where it is nonzero, make this the last coordinate direction and divide by its leading scalar. This gives a monic relation for that variable. Continue on the remaining graded subalgebra. One ends with independent degree-one variables over which the ring is finite by the monic equations. There are at most $m$ of them. Independence would otherwise fail on every component by X2 and hence on their union by multiplying the relations. For a nonreduced finite module sum over powers of the radical of its annihilator. Each resulting finite graded module satisfies the bound by counting monomials in the remaining variables on a finite homogeneous generating set.

Conversely, for **every** nonzero vector $w$ in any Weyl module, if $\mathcal W_j$ denotes Bernstein degree at most $j$, the map
$$
 \mathcal W_j\longrightarrow
      \operatorname{Hom}(\mathcal W_j w,\mathcal W_{2j}w)
$$
by action is injective. A nonzero operator of degree $b\le j$ can be reduced to a nonzero scalar by $b$ commutators with individual letters. In normal order such commutators are signed partial derivatives. Select the exponents of a monomial of highest total degree. In the expanded commutators at most $j$ letters occur on the right of the operator, so it could not have killed $\mathcal W_j w$. It follows that
$$
         \dim\mathcal W_{2j}w\ \ge\
                 \sqrt{\binom{2m+j}{2m}} .
$$
This lower bound is uniform. For any finite strictly increasing submodule chain choose one such vector per successive nonzero quotient, represented at some fixed finite level. With the induced filtrations, dimensions at level $2j$ plus the largest of these finitely many offsets add within the dimension of $N$ at that level. Divide by $(1+j)^m$ and let $j$ grow. The upper bound on chain length is independent of the chosen offsets and the chain. This proves finite length, including for $m=0$.

## X4. The intrinsic module on a chart

Localization at a polynomial $f$ means ordinary $R$-localization, with each derivative extended by the quotient rule. The extended algebra $\mathcal W_f$ is generated by $R_f$ and the derivatives. The same algebra is obtained using $u,t$ of X2 and their partial derivatives, by the two chain rules. In particular the new derivatives commute and the ordered words remain independent. For instance apply iterated commutators with the new coordinates to isolate coefficients, then evaluate on one. Localization is exact by clearing denominators.

On a chart where $O$ is $t=0$, denote the derivations by $D_{u_j},D_{t_i}$. Define the local module
$$
 \Delta=\mathcal W_f\Big/
       \left(\sum_i\mathcal W_f t_i+
                    \sum_j\mathcal W_f D_{u_j}\right),\qquad
       \delta=[1].
 \tag{25}
$$
It has the vector space description
$$
             \bigoplus_\alpha D_t^\alpha\,\mathbf C[O_f]\,\delta .
$$
Indeed the order $D_t^\alpha b(u,t)D_u^\beta$ is a basis over the coefficient space in the middle by commuting through functions in decreasing differential degree. In this order the left ideal generated by the $t_i$ has just coefficients in $(t)$ because $D_u$ commutes with $t$. The remaining left ideal has precisely the terms with $\beta\ne0$. This proves the assertion and also describes the order filtration of $\Delta$ by $|\alpha|$.

This is a simple module. Multiplication by suitable powers of $t$ extracts from any nonzero vector a nonzero $b(u)\delta$ by the highest normal derivative of the vector. Inside this summand $D_u$ acts by differentiation and the coefficient ring is an open localization of the polynomial ring in $u$. Clear a denominator, then take enough derivatives of a highest monomial to obtain a nonzero constant. The resulting $\delta$ generates.

The line of vectors killed by all normal functions, taken over $\mathbf C[O_f]$, has a coordinate-free description. Let $c=m-d$ and
$$
      \mathcal L_b=\bigwedge^c(E/\mathfrak h b),\qquad b\in O.
$$
This is the determinant of the **normal** space, with its natural $H$ action. The quotient and its sections are given by minors on X2. A local frame $\ell$ is the exterior product of the normal coordinate vector fields $D_{t_i}$ modulo tangents, using one for $c=0$. For an infinitesimal vector field
$$
       v(Y)=\sum_j a_j D_{u_j}+\sum_i b_i D_{t_i}
$$
the $b_i$ vanish on $O$. The infinitesimal action on sections of $\mathcal L$ differentiates functions by $v(Y)$ and sends the frame to
$$
               -\sum_i (D_{t_i} b_i)|_{O}\,\ell .
 \tag{26}
$$
In fact the action on a vector field is the bracket with $v(Y)$, by differentiating pushforward of the vector field over inverse motion of the base. Project the bracket with each $D_{t_i}$ to the normal space and take trace. In (25) the same identity holds on $\delta$, by commuting $b_i$ past $D_{t_i}$. Thus the sign in (26) is determined by the left module convention.

## X5. Existence and uniqueness for each orbit

Let $I$ be the ideal of $\overline O$. Let $S_O$ be the $R$-span of the sections of $\mathcal L$ on $O$ obtained by projecting constant elements of $\bigwedge^c E$. These sections generate each fibre. On any chart of X2 their localization is the full free rank-one module of sections. Indeed the frame given by the coordinate vector fields is a linear combination of the constant wedges with coefficients regular on the ambient chart. Restriction to this open is injective after localization, since equality of sections there implies equality on the irreducible orbit. The module $S_O$ is finite, killed by $I$, and locally rational for $H$ by the finite-dimensional generating span and the polynomial action on functions.

Take $\mathcal W\otimes_R S_O$ and impose, by taking the left submodule of relations,
$$
        v(Y)\otimes s=1\otimes Y.s
           \qquad(s\in S_O,\ Y\in\mathfrak h).
 \tag{27}
$$
Call the quotient $D_O$. The relations are $H$-stable. The action on the first tensor factor differentiates by $[v(Y),-]$ and that on the second by the section action. Therefore (27) gives strong equivariance. The module is generated by the finite wedge span. Its support as an $R$-module is contained in $\overline O$, since the generators are killed by $I$ and any word in derivatives is killed by a sufficiently high power of $I$ on them. This last assertion follows by commuting ideal factors through one derivative at a time.

Localize (27) on X2. It extends to sections with denominators there by the differentiation rule. With the frame $\ell$ we have $t_i\ell=0$. Commuting the normal terms in $v(Y)$ gives exactly (26), leaving the equations $\sum a_j D_{u_j}\ell=0$ on the chart. The tangential coefficients have rank $d$ along the orbit by the definition of $d$. Shrink the chart at the chosen point by a nonzero $d$-minor. Then the equations are exactly $D_{u_j}\ell=0$. They hold for the frame, and (27) for all other sections follows by the product rule. This proves $D_{O,f}=\Delta$ on that open. In particular this construction has not killed the local generator. By X3 a composition series of $D_O$ exists. Localize the series. Exactly one simple factor has nonzero localization since $\Delta$ is simple. It has dense support orbit $O$, as its support is invariant, contains this chart of $O$ and lies in $\overline O$.

We give the details of uniqueness. If $N$ is a simple Weyl module, every nonzero vector $w$ generates it. The base support, the points where its localizations as an $R$-module are nonzero, is the closed set cut out by $\operatorname{Ann}_R(w)$. Indeed vanishing of $w$ after localization also kills all derivatives of $w$ there. If $N$ is strongly equivariant the set is invariant. It is irreducible. Otherwise write it as $Y_1\cup Y_2$ with both proper and ideals $I_1,I_2$. Some power $(I_1 I_2)^b$ kills $w$ by finite generation and the radical test. Some $q\in I_2^b$ has $qw\ne0$, since the support is not contained in $Y_2$. That vector has support in $Y_1$, a contradiction. Thus the support is the closure of one orbit $O$, by finiteness of the orbits.

Take $I$ as above and choose a nonzero vector killed by $I$, using the last nonzero power on a generator. The $R$-module $T$ generated by its finite $H$-span is killed by $I$ and is equivariant. On the orbit it is a nonzero vector bundle. For a direct proof, take a basis over the fraction field of the orbit closure and clear finitely many denominators in a finite presentation. This gives freeness on a nonempty open, and its translates cover $O$. Nonvanishing follows from the support of the chosen nonzero vector. In any localization $T$ consists of vectors killed by the normal functions. Also $v(Y)$ preserves it by strong equivariance.

For an element $Y$ of the Lie stabilizer at a point $a$, the tangential coefficients in X4 vanish at $a$. To evaluate the corresponding terms in the fibre of **$T$**, note that $D_{u_j}$ preserves $T_f$ after shrinking at $a$. Indeed commute normal terms to the right on $T_f$ and solve for the $D_{u_j}$ using the same tangential minor as in (27). Thus the stabilizer differential on $T_a$ is the scalar in (26). The whole stabilizer acts by its determinant character on the normal quotient, since division by that character gives zero derivative and the stabilizer has the rational lines in X1. Pick any injection $\mathcal L_a\to T_a$. Transport gives a well-defined equivariant bundle injection $\mathcal L\to T|_O$, regular by the sections of X2. In a principal chart around $a$ its value on $\ell$ is a nonzero section in $T_f$. For example one can use the transported fibre vector via the explicit section $h(b)$ of X2 and then clear any denominators in that chart. Differentiating equivariance proves (27) for this value. Hence it gives a nonzero homomorphism from $\Delta$ to $N_f$.

For a simple module with nonzero localization, $N\to N_f$ is injective since its kernel is a Weyl submodule, and $N_f$ is simple over $\mathcal W_f$. A nonzero submodule there contains a nonzero element of $N$ by multiplying by a denominator. Thus the preceding map is an isomorphism. Any two such simple modules embed on a common smaller open into the same $\Delta$. Their images as global Weyl modules intersect nontrivially by clearing a denominator on one nonzero vector. By simplicity they agree. The resulting isomorphism preserves $H$ by the differential and connectedness as in X3. This proves the required bijection over all orbits.

## X6. The two filtrations have the same support

Take a finite $H$-stable generating span of $N$ and a weight basis $w_i$ for the central dilation in X1, with weights $b_i$. For the order filtration give each generator degree zero. For the Bernstein filtration shift the generator to degree $C-b_i$ with $C\ge\max b_i$. These are good filtrations, so each computes its own intrinsic support by X3.

A term $x^\alpha\partial^\beta w_i$ has weight $b=b_i-|\alpha|+|\beta|$ and shifted Bernstein degree
$$
               C+2|\beta|-b .
$$
Thus on weight $b$ the order filtration at level $j$ is exactly the Bernstein filtration at level $C+2j-b$. On that weight the preceding Bernstein level gives order $j-1$. This is an equality of spans, by weight projection, so remains true for all relations. It identifies the two graded modules after forgetting degrees. Multiplication by a coordinate lowers weight by one and preserves order, while differentiation raises weight and order by one. Both symbols therefore agree with their Bernstein actions.

The projection of $\operatorname{Ch}N$ to the first space is now exactly the base support in X5. For order, localization in the base commutes with taking symbols since all functions have degree zero. Each level is a finite $R$-module. At a base point a nonzero localized module has a first nonzero localized level and a nonzero graded piece there. By Nakayama that piece has a nonzero fibre. In the other direction all pieces are zero for a zero localized module. The full graded module is finite over the polynomial ring of positions and derivative symbols, so a nonzero fibre has a point in its support by the maximal ideal test. This proves the projection claim without any assumption that general affine projections are closed.

For a simple module with dense orbit $O$ its characteristic support contains the **entire conormal closure** over $O$. Indeed on the chart of X5 use the order filtration in (25). Its symbol module has the equations $t=0$ and the tangential derivative symbols zero, with free normal symbols by the explicit basis. In the ambient cotangent coordinates this is exactly the conormal by the chain rule. Independence of the localized order filtration and the preceding equality of supports give the claim on a dense chart and hence on its closure.

## X7. The orbit picked out by exchange

Exchange the Weyl generators by
$$
      \mathcal W(E)\longrightarrow\mathcal W(E^*),\qquad
        x_i\longmapsto \partial'_i,\qquad
        \partial_i\longmapsto -x'_i .
 \tag{28}
$$
This is an algebra isomorphism by the defining brackets. It intertwines the linear changes of basis. The image of $v_E(Y)$ is $v_{E^*}(Y)+\operatorname{tr}_E Y$ by interchanging one pair of letters. Transport a left module by the inverse isomorphism and twist its $H$ action by $\det_E^{-1}$ to restore strong equivariance. The inverse operation restores the module. Since (28) preserves the Bernstein filtration, the characteristic support is transported by $(a,\xi)\mapsto(-\xi,a)$. The determinant twist does not affect it.

The exchange takes (24) to the analogous variety for the dual arrows by the negative-transpose infinitesimal action. It permutes the irreducible components. Denote the resulting bijection between orbit sets by $O\mapsto O^\circ$. Write $O\mapsto F(O)$ for the dense base orbit of the transformed simple module at $O$. By X5 and invertibility of (28) this too is a bijection. By X6 the characteristic support of that transformed simple contains the conormal closure at $O^\circ$. Projecting gives
$$
             \overline{O^\circ}\subseteq \overline{F(O)} .
$$
Sum dimensions over the finite set of orbits. The two sums agree by the bijections. Strict inclusion at any term would give a strict dimension increase there. Thus $O^\circ=F(O)$ for every $O$. This proof leaves room for other components in a characteristic support. It identifies the **one** component whose two projections have the required dense orbits.

In particular suppose $\operatorname{Ch} N$ for a simple strongly equivariant module has a point with a prescribed open condition on the arrows, and has a point with a prescribed open condition on the reverse arrows. The two conditions hold simultaneously on a nonempty open of the conormal closure of the dense orbit of $N$. Indeed both projections of that closure are dense in the respective base supports by the result just proved. Each condition therefore cuts a nonempty open there, and the closure is irreducible. This is the form of exchange needed for [#408](https://github.com/jiajunma/unipotentrepn/issues/408).

**Checks.** If $E=0$ the only orbit is a point, the algebra is $\mathbf C$ and the only strong simple has trivial action. At the closed orbit $0$ in a nonempty space, (25) is the module freely generated by derivatives on $\delta$ killed by all coordinates. Exchange gives the polynomial module, whose support is the entire dual space. On a single unrestricted rectangular arrow of rank $b$ the reverse conormal equations are $XY=YX=0$. The reverse arrow is a map from the cokernel to the kernel. Its largest rank is the smaller dimension of the two vertex spaces minus $b$, attained on an open minor. This is precisely the involution obtained by reversing again.

For [#417](https://github.com/jiajunma/unipotentrepn/issues/417) formalize `BMSZ.AC.TypeA.Chain.transport_chart` first, then the normal ordered basis (25), `delta_on_orbit` and `simple_over_orbit`. For [#418](https://github.com/jiajunma/unipotentrepn/issues/418) the independent weight identity of X6 and the dimension sum of X7 give `conormal_exchange`. Neither step requires a global category of sheaves of differential operators.
