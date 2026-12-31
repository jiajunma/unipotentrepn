# Evaluation on the punctured family of normalized induction

[Proposition 9.5](induction-proof.md) · [The two parameters](compact.md) · [Effective coefficients](compact-generation.md) · [Evaluation kernel #791](https://github.com/jiajunma/unipotentrepn/issues/791) · [Surjectivity #792](https://github.com/jiajunma/unipotentrepn/issues/792) · [Geometric fibres #793](https://github.com/jiajunma/unipotentrepn/issues/793)

Use the actual groups $K_0\subset K$ and $H_0\subset H=Z_K(a)$ from [C1](compact.md#c1-the-actual-groups). All group actions on coefficients are left actions. A regular map to an arbitrary vector space means a **finite** sum of regular scalar functions times constant vectors. We give a direct proof of the fibre identification in CF4 and D4, including the passage from complex points to formal paths. No choice of an algebraic section of $K\to K/H$ is used.

## CFM1. A compact mean from finite-dimensional spaces

The following construction supplies all the averages in C2, CF2 and the compact approximation in [V1](passage.md#v1-an-elementary-compact-approximation). It applies to a compact matrix group $C$, including a compact group made faithful by adjoining a unitary character distinguishing the two lifts. We use its given topology. For any continuous finite-dimensional complex representation $r$ choose an initial positive Hermitian matrix $Q$. Take the convex hull of the matrices $r(h)^*Qr(h)$. It is compact. In real dimension $d$, any convex combination with more than $d+1$ terms can be shortened by varying its coefficients along a nonzero affine relation until one reaches zero. The hull is therefore a continuous image of a compact set. The matrices have a common positive lower bound by compactness, and so does their hull.

For each $h$ the absolute determinant of $r(h)$ is one, by boundedness of all positive and negative powers. Thus congruence preserves the determinant of the forms in the hull. Its maximum is unique. Indeed, reducing one of two distinct positive matrices to the identity and diagonalizing the other gives strictly larger determinant at their midpoint than the geometric mean, by $(1+t)/2\ge\sqrt t$ on each eigenvalue and strict inequality on at least one. The maximizing form is invariant. Taking orthogonal complements now proves complete reducibility in every finite dimension. The projection to fixed vectors along the span of $v-r(h)v$ is intrinsic, since the orthogonal complement of that span is the fixed space. In particular it is compatible with every intertwiner. For each $v$ this projection lies in the convex hull of its translates. In an invariant norm the vector of least norm in that compact convex hull is unique by the parallelogram identity, hence fixed, and all points in the hull have the same fixed projection.

A continuous scalar function on $C$ whose left translates have finite span belongs to such a representation. Continuity on the span follows by choosing finitely many evaluations that separate a basis. Left projection yields a constant, whose value we denote by $m(f)$. Projections agree on larger spans. Right translation preserves $m$ because it intertwines left translations and fixes constants. Thus $m(1)=1$, $|m(f)|\le\|f\|_\infty$, and $m$ is positive by the convex hull description. Inversion preserves the mean. For finite translation vectors, $f(gh)$ is a finite sum of products of a function of $g$ and a function of $h$ by expansion in a basis of translates. This also shows that $f(h^{-1})$ has finite translate span by using the inverse representation matrices. The inverted mean is left and right invariant, and any two such means agree by applying them in either order to $f(gh)$. If $f\ge0$ is nonzero, finitely many left translates have sum bounded below by a positive constant, so $m(f)>0$.

For clarity, the same mean extends to all continuous scalar functions. In a faithful unitary model let $A$ be the real polynomials in real and imaginary parts of entries. This is an algebra of finite translation vectors containing constants and separating points. Its uniform closure is closed under absolute value. On $[-1,1]$ the polynomials $p_0=0$, $p_{n+1}=p_n+(x^2-p_n^2)/2$ increase to $|x|$, since the error is multiplied by $1-(|x|+p_n)/2$. On $|x|\le\varepsilon$ the error is already at most $\varepsilon$, and elsewhere it decreases geometrically. Rescale for any bounded interval. Hence the closure is closed under finite maxima and minima. Given a real continuous $f$ and $x,y\in C$, an affine function of a separating polynomial agrees with $f$ at $x$ and $y$. For fixed $x$, a finite maximum of such functions equals $f(x)$ at $x$ and exceeds $f-\varepsilon$ everywhere, by a finite cover in $y$. The minimum of finitely many of these maxima approximates $f$ within $\varepsilon$, using a finite cover in $x$. This proves density, also for complex functions by taking both parts. The mean extends by the bound above and retains all the asserted properties, including strict positivity by finite translates. For this model the conjugate entries on the compact form are entries of the inverse transpose.

For a continuous function $f:C\to W$ into a complete Fréchet space, take uniform approximations by finite sums of continuous scalar functions times vectors. To control the first $n$ seminorms within $1/n$, use a finite covering by metric balls on which those oscillations are small. Use weights $\max(0,r_i-d(h,h_i))$ divided by their positive sum, and the values at the centres. For finite sums the scalar mean on coefficients is independent of the expression, by linearity on the finite span. Its value belongs to the closed convex hull of the values. Indeed the positive weights of the same approximations in that span have means summing to one and converge in the averaged sums by the scalar estimate on a basis. The mean therefore has the corresponding supremum bound for every continuous seminorm. Passing to the limit gives a well-defined vector integral by completeness. It commutes with continuous linear maps by construction. The construction on products allows either order of averaging since finite sums of separated approximants, obtained with product weights, suffice. No integration into a bare infinite-dimensional algebraic module is needed.

Here is the concentration estimate for V1 using only continuous functions. Given the continuous polynomial $0\le b\le1$ with unique maximum $b(1)=1$, write $b_n=b^n/m(b^n)$ for positive integers $n$. For a neighbourhood of $1$ choose $0<c<d<1$ with $b\le c$ off that neighbourhood. The nonnegative function $(b-d)_+$ is nonzero, so the denominator is at least $d^n m((b-d)_+)$. If a nonnegative continuous $f$ is at most $\varepsilon$ on the neighbourhood and at most $M$ globally, then $b^n f\le\varepsilon b^n+Mc^n$ everywhere. Hence $m(b_n f)$ has upper limit at most $\varepsilon$. For a seminorm apply this to the seminorm of the difference of orbit values, using positivity and the finite convex sums above. This also handles a one-point group.

## CFM2. Descent of scalar coefficients

Write $A=\mathbf C[K]$, $q(g)=gag^{-1}$ and $T_0=\mathbf C[q_{ij}]\subset A$. For the group in C1 we have
$$
                     A^{H_0}=T_0.
$$
Here right invariance is tested on the real compact Levi. On $K_0$ the map to its compact orbit $B=q(K_0)$ is a continuous surjection with fibres the right $H_0$-cosets by C1. Thus any such invariant $f$ descends to a continuous scalar function on $B$, since the map is closed by compactness. The image of $q$ commutes with the antilinear real or quaternionic structure $J$. Writing $Jv=J_0\bar v$ gives $\bar q=J_0^{-1}qJ_0$. Consequently the real and imaginary parts of each entry on $B$ are complex linear combinations of the entries. The maximum and minimum argument of CFM1 proves uniform approximation of $f|_{K_0}$ by elements of $T_0$.

We explain why this approximation gives an exact polynomial. Let $U$ be a finite left-translate span containing $f|_{K_0}$ and let $\Sigma$ be its finite set of simple types. Matrix polynomials with a sheet have finite translate span by multiplication in $K$. On scalar functions apply
$$
 \mathcal P F(g)=\int_{K_0} b(h) F(h^{-1}g)\,dh,\qquad
 b(h)=\sum_{\tau\in\Sigma}\dim(\tau)\,\overline{\operatorname{tr}\tau(h)} .
$$
This is the mean of CFM1. To verify that it fixes $U$, average the operators $\tau(h)A'\sigma(h)^{-1}$ between unitary simple factors. Every such average intertwines. It is zero for inequivalent factors, and for equal factors the eigenvalue argument and trace give $\operatorname{tr}(A')/\dim(\tau)$ times the identity. Taking matrix units and summing the diagonal entries gives the asserted character formula. The image of $\mathcal P$ on **all** continuous functions is finite dimensional. Substitute $h=gk^{-1}$ and expand $b(gk^{-1})$ into its finitely many matrix coefficients. Its restriction to $T_0$ has image in $T_0$ by stability under left translation and finite spans. The bound $\|\mathcal P F\|_\infty\le\|b\|_\infty\|F\|_\infty$ now puts $f|_{K_0}$ in the closure of this finite-dimensional image, which is closed. For instance, evaluating at a finite separating set makes convergence of basis coefficients immediate. Regular equality on $K$ follows by the translated Cayley charts and the two lifts in [C8](compact.md#c8-analytic-and-covering-details). The reverse inclusion is immediate from $ha=ah$. This includes the kernel of the cover. In particular, the scalar replacement in [CF2](compact-generation.md#cf2-replacing-the-coefficients-of-a-relation) has image in the indicated polynomial ring.

## CFM3. Lifting values on the full cover

Let $U$ be any locally algebraic $H$-module with action $\rho$ and put
$$
 F(U)=\{f\in A\otimes U:f(gh)=\rho(h)^{-1} f(g)
                   \text{ for }h\in H_0\}.
$$
The action on each finite span and regular density on $H$ give the same equations for all $h\in H$. The restriction $A\to\mathbf C[H]$ is onto. In the Witt coordinates the subgroup has block diagonal matrix image cut out by $ga=ag$. Every block entry is a restriction of a matrix entry, the inverse of the entire matrix is the bilinear adjoint, and the coordinate of a lift and its inverse restrict to the two corresponding coordinates on $H$. These generate the regular functions in the closed matrix model, since the group is written with inverses as affine coordinates. In particular in type $M$ the restricted coordinate is the **product** of the two root coordinates on the pullback to the product Levi. If one starts with the two roots, reduce their exponents modulo two using their squares and the inverse determinants. Invariance under simultaneous negation leaves just the even-even and odd-odd terms. Each of these descends using the product. This also proves the generation assertion when one of the underlying matrix blocks is empty.

Fix $u\in U$. Choose a finite $H$-stable subspace $U_0$ containing it. The regular map $h\mapsto\rho(h)^{-1}u$ takes values there and extends coordinate by coordinate to some $b\in A\otimes U_0$. Define
$$
                  f(g)=\int_{H_0}\rho(h)b(gh)\,dh .
$$
In this formula the inverse occurs only inside the prescribed values of $b$. Expand $b(gh)$ by matrix multiplication into a finite sum with scalar functions of $g$ in $A$. Thus the mean uses only finitely many coordinates in $U_0$ and $f$ is regular. For $k\in H_0$ change variables $h'=kh$ to get $f(gk)=\rho(k)^{-1}f(g)$. Evaluation at one gives $u$, since the integrand there is constant. This proves surjectivity even if $U$ has no finite basis. The common kernel of a product Levi acts trivially on this action since it was given on the quotient, so the formula works in the genuine summand.

Let $\mathfrak m_a=\{p\in T_0:p(1)=0\}$. The [left-translate argument of CF4](compact-generation.md#cf4-what-happens-to-the-actual-fibres) applies with $D(h)=\rho(h)^{-1}$, which is injective. It uses only scalar replacement proved in CFM2. [ACPI22](../../../CombUnipotent/LeviExtension/CovariantKernel.lean) proves this kernel calculation even for an arbitrary injective family of right operators on an intermediate subgroup between the real compact and full Levi. It gives $\ker\operatorname{ev}_1=\mathfrak m_aF(U)$. This ideal is generated by the entries of $q-a$, since subtracting the value of a monomial at $a$ is a sum of its successive single-factor changes. We have therefore proved the linear isomorphism
$$
         F(U)/(q-a)F(U)\ \xrightarrow{\ \operatorname{ev}_1\ }\ U .
         \tag{E}
$$
The action of $h\in H$ on the left by translation through $h^{-1}$ is $\rho(h)$ on the right, since $f(h^{-1})=\rho(h)f(1)$. All assertions commute with equivariant linear maps of $U$, by evaluation. The lift $b$ need not be natural. [ACPI23](../VERIFICATION.md) proves [extension of covariance](../../../CombUnipotent/LeviExtension/LeviCovariance.lean), the [ideal generators](../../../CombUnipotent/LeviExtension/LeviPointGenerators.lean), [injection](../../../CombUnipotent/LeviExtension/CovariantInjective.lean), [surjectivity](../../../CombUnipotent/LeviExtension/CovariantSurjective.lean), the [isomorphism (E)](../../../CombUnipotent/LeviExtension/CovariantFibreEquiv.lean) and the [translated action](../../../CombUnipotent/LeviExtension/CovariantStabilizer.lean). Formula (F) for the total matrix below requires an additional argument.

**Averaging without a topology on $U$.** Here are algebraic details for the application of the scalar mean. Define the coordinate ring of the compact subgroup by adjoining the restricted ambient generators. Each of its elements has an ambient lift by induction on sums and products, starting with the specified generators and constants. Inversion preserves the ambient scalar ring by the bilinear adjoint and the two vacuum coordinates. Restriction and inversion therefore also lift vector-valued regular functions by induction on scalar multiples of constants. In particular the orbit map of the inverse action on a fixed vector lifts as asserted above.

For any subgroup $H_0$ and normalized scalar mean $R$ on its functions, there is a linear map $M:(H_0\to U)\to U$ satisfying
$$
    l(M y)=R(h\mapsto l(y(h)))
$$
for all linear $l$ and all finite-span functions $y$. To see this, the right side is a functional on the algebraic dual of $U$, linear in $y$. Evaluation injects $U$ into its double dual since the linear coordinate on the span of any nonzero vector extends to the whole space. Extend the inverse on its image to a linear retraction of the double dual by extending a basis. Compose with this retraction. For $y=c\,u$ the double-dual element is evaluation at $R(c)u$ and hence fixed by the retraction, and finite sums give the assertion. No value of this extension on an infinite-span function is needed.

Write $Y_g(h)=\rho(h)b(gh)$. For each $g$ this is regular on $H_0$ by writing $b$ as a finite sum and using regularity of the orbit maps. Thus the scalar functions tested by the mean are continuous on the real compact Levi. In $g$ the family $Y$ is regular into the space of all functions of $h$. Indeed use the translating family of CF4 with the translating parameter inverted, then apply the fixed linear map $y\mapsto(h\mapsto\rho(h)y(h))$. Consequently $g\mapsto M(Y_g)$ is regular. For $k\in H_0$,
$$
   Y_{gk}(h)=\rho(k^{-1})Y_g(kh).
$$
Test by $l$, use left invariance on the continuous coefficient for $l\circ\rho(k^{-1})$, and separate by all $l$. This proves covariance of the averaged lift. The integrand at $1$ is the constant function with the prescribed value. This proves (E) on the real compact Levi before using density or any extension of scalars.

**Why covariance extends to every component.** Here is a direct proof of the density assertion in the first paragraph, also for the product of the two vacuum coordinates. Put $K$ equal to the entire cover and $H=Z_K(a)$ as above. Let $x$ be a regular scalar function on $K$ vanishing on $H_0$. Write $R$ for the normalized mean on $H_0$ used in CFM2. If $z\in H$ and $b$ is a regular function on $H_0$, extend $b$ to $\tilde b$ on $K$ by the preceding generator argument. Apply CFM2 to
$$
     y(g)=\tilde b(z^{-1}g)x(g).
$$
The function $g\mapsto R_h y(gh)$ is in the orbit algebra. Its values at $z$ and $1$ coincide because $z$ fixes $a$. Its value at $1$ is zero, hence
$$
      R_h\, b(h)x(zh)=0.                                      \tag{D}
$$

Fix $z\in H$. The map $u\mapsto(k\mapsto x(zu^{-1}k))$ from $H_0$ to the space of all functions on $K$ is regular by restriction of the translating family in CF4. Choose a basis among its values, say at $u_i\in H_0$. Its coefficients $b_i$ are regular on $H_0$. Evaluating this expansion at $u=k=h\in H_0$ gives
$$
     x(z)=\sum_i b_i(h)x(zu_i^{-1}h).
$$
Average over $h$. Each $zu_i^{-1}$ belongs to $H$, so (D) makes every term zero. This proves $x|_H=0$. In particular for fixed $g$ the coefficient of $f(gh)$ under any linear form on $U$ agrees with that of $\rho(h^{-1})f(g)$ on all $H$ if it does on $H_0$. Indeed the two coefficients are restrictions of ambient regular functions by left translation and the inverse lift, respectively. Apply the vanishing result to their difference and separate by linear forms. The same proof works on any subgroup between $H_0$ and $H$ whose coefficients are regular in the restricted generators. Neither the existence of covariant lifts nor an identification of their fibres enters this proof.

## CFM4. Changing the field and evaluating the total matrix

[Grading relations #798](https://github.com/jiajunma/unipotentrepn/issues/798) · [Middle quotient #799](https://github.com/jiajunma/unipotentrepn/issues/799)

Let $N$ be a finite $H$-equivariant $\mathbf C[\mathfrak p']$-module with nilpotent support, possibly with a thickening. Require local algebraicity of its action. In particular this applies to the symbol and to each reduced layer of [C4](compact.md#c4-computing-the-symbol). Let $y$ be the middle matrix of the coordinate functions acting on $N$. Put $P^\times=F(N)[s,s^{-1}]$, with target entries acting by
$$
              x(g)=g(sa+j(y))g^{-1}.
$$
Here $j$ is the middle inclusion and the covariance of $y$ makes the entries of $x$ operators on $P^\times$. We also allow $s=1$ with no variable. Denote extension from $\mathbf C$ to a field $\Omega$ by a subscript $\Omega$ in this paragraph.

The coaction of $H$ on $A\otimes N$ uses right translation of the first factor and $\rho(h)$ on the second. It is a linear map to $(A\otimes N)\otimes\mathbf C[H]$, since each coefficient has a finite stable span. Its difference with $v\mapsto v\otimes 1$ has kernel $F(N)$. Indeed regular identities here are detected on $H_0$ by C8, testing each of finitely many components. After extension, its kernel is $F(N)_\Omega$. To check this write a vector as a finite sum with linearly independent scalars in $\Omega$ over $\mathbf C$. The image is zero exactly when each old component has image zero. This proof works with infinitely many possible equations. In particular all identities needed for evaluation hold at every $H(\Omega)$-point. Equivalently one can impose covariance at all those points, since they already include $H(\mathbf C)$. The same argument on the left gives translations by $K(\Omega)$. Equation (E) extends by linearity since quotient and extension commute, as one sees on a vector space basis adapted to the subspace. This uses no mean over $\Omega$.

**The extended kernel in generators.** We give the details for (E) that will also let us compare the entry operators of the total matrix. Write $F=F(N)$ and put $b_i=q_i-q_i(1)\in B$ for all matrix entries in the bilinear pairing. For a linear operator $D$ write $D_\Omega=1\otimes D$. Denote multiplication by $b$ on $F$ by $M_b$. In general, for any commutative complex algebra $B$, a $B$-module $F$ with compatible complex scalars and an arbitrary family $(b_i)$ in $B$,
$$
          (b_i\mid i)F=\sum_i\operatorname{im}M_{b_i}
$$
as complex subspaces. The inclusion from right to left follows from the definition of an ideal product. For the other inclusion a product $b f$ with $b=\sum_j a_j b_{i_j}$ equals $\sum_j b_{i_j}(a_j f)$. Add the finitely many products occurring in an element of the ideal times the module. This argument includes the empty family.

Choose a basis of $\Omega$ over the complex numbers. For any complex space $Z$, every tensor in $\Omega\otimes Z$ expands uniquely as a finite sum of those basis elements tensored with vectors in $Z$. Existence follows by expanding each scalar in a presentation by pure tensors. For uniqueness apply the individual coefficient functionals to the first factor. Any extended linear map acts coefficient by coefficient. Its kernel and its image therefore extend, as does a sum of subspaces, since each expression uses only finitely many indices. In particular evaluation $e_\Omega$ is onto, and by (E) and the point generators,
$$
           \ker e_\Omega=\sum_i\operatorname{im}(M_{b_i})_\Omega .
$$
It induces a linear isomorphism from the quotient by this sum to $\Omega\otimes N$, taking the class of $c\otimes f$ to $c\otimes f(1)$. Indeed the formula is the extended map on representatives, the kernel calculation gives injectivity and evaluating lifts of the finitely many coefficients gives surjectivity. This does not require $N$ to be free over its coordinate ring. The proof applies to the real compact covariance equations as well as their extensions to the full Levi, and to a zero fibre.

**Translating a section by a geometric point.** Here is a construction of the translation used below, with no finite-dimensionality assumption on the coefficient space. For a complex algebra $A$ of functions on a set $G$ and a vector space $U$, send $a\otimes u$ to $g\mapsto a(g)u$. This embeds $A\otimes U$ in the space of functions. To see injectivity, fix a basis of $U$ and read each coordinate of a function. For a tensor, each such coordinate is an element of $A$, and only finitely many are nonzero in the entire expansion since the tensor is a finite sum. A tensor giving the zero function therefore has all coefficients zero. The image is exactly the regular functions in the sense of CFM3.

For a character $\chi:A\to\Omega$ write $E_\chi$ for the map on that image sending $a\otimes u$ to $\chi(a)\otimes u$. To work on a single function space we may extend it linearly to all functions by choosing a complement of the image. The following identities only involve its restriction. For regular $y:G\to U$, one has $E_\chi(ay)=\chi(a)E_\chi(y)$, and any fixed complex linear map on $U$ commutes with evaluation after extending that map by scalars. Both identities follow on a constant vector times one scalar by multiplication in $\Omega$, then on all finite sums.

Suppose $T(g):U\to W$ is linear and $g\mapsto T(g)u$ is regular for every $u$. There is a unique $\Omega$-linear operator $T_\chi$ taking $1\otimes u$ to $E_\chi(g\mapsto T(g)u)$. The prescription is complex linear in $u$, so the tensor relations give existence as well as uniqueness. Then
$$
    E_\chi(g\mapsto T(g)y(g))=T_\chi E_\chi(y).
$$
Indeed expand $y$ as a sum of constant vectors times scalars. Each image is regular and the scalar identity gives the equation on each term. This proves compatibility with composition of regular operator families by taking $y$ to be the second family applied to a fixed vector. The identity family specializes to the identity. In particular pointwise inverse families specialize to inverse operators.

Take $G=K$ with its full cover coordinate ring, and $U=F(N)$. Use $T(g)f:k\mapsto f(gk)$ and $S(g)f:k\mapsto f(g^{-1}k)$. These preserve regular covariance, since translation is regular and commutes with the right action. Their dependence on $g$ as functions with values in all functions of $k$ is regular by the translating family of CF4 and inversion. To obtain regularity with values in $F(N)$, apply a fixed linear retraction onto this subspace. Such a retraction is obtained by extending a basis. Thus $T_\chi$ and $S_\chi$ are inverse. Commuting evaluation at one with specialization gives
$$
       e_\Omega(T_\chi(c\otimes f))=c E_\chi(f).
$$
Consequently the kernel at $\chi$ is the inverse translate of the kernel in the preceding paragraph. Every statement remains true on each component of the covering group. The inverse in $S(g)$ and the order $gk$ here specify the action used when changing the frame.

[ACPI24–28](../VERIFICATION.md) prove [evaluation after scalar extension](../../../CombUnipotent/LeviExtension/GeometricEvaluation.lean), [specialization of regular operators](../../../CombUnipotent/LeviExtension/RegularOperatorAction.lean), [translation and its inverse](../../../CombUnipotent/LeviExtension/GeometricTranslation.lean) and [the quotient by the translated grading relations](../../../CombUnipotent/LeviExtension/GeometricEvaluationQuotient.lean). The passage from those relations to the total matrix quotient in (F) is separate.

Fix $s_0\in\Omega^\times$. For a point $x_0=s_0a+j(y_0)$ with $y_0$ nilpotent in the middle slice, we claim
$$
 \frac{P^\times_\Omega}{(s-s_0,\,x-x_0)P^\times_\Omega}
   \ \simeq\
 \frac{N_\Omega}{(y-y_0)N_\Omega}.
 \tag{F}
$$
For the unit symbol omit $s-s_0$ and set $s_0=1$. Evaluation at $s_0$ first gives $F(N)_\Omega$. The kernel assertion follows by subtracting the value from a Laurent polynomial after clearing its negative powers. Choose a positive odd exponent $l$ killing both $y$ on the whole coefficient module and $y_0$ as a matrix. Such an exponent exists by [CF1](compact-generation.md#cf1-the-effective-matrix) and nilpotence at the point. Since $a^3=a$ and both cross products vanish,
$$
      (x/s_0)^l=q,\qquad (x_0/s_0)^l=a .
$$
Thus the entries of $q-a$ take the module into $(x-x_0)F(N)_\Omega$, by telescoping the difference of the two powers. These are identities in commuting coefficient operators, even though the two matrices need not commute. All the entries commute with the scalar operators $q_{ij}$. We may first divide by $q-a$ without changing the final quotient. Under (E) the remaining operators become the entries of $j(y-y_0)$ by evaluation at one. They generate exactly $(y-y_0)$ because the middle inclusion has a linear left inverse. This proves (F), including the case $N=0$.

**Recovering the grading relations on the module.** We spell out the implication used in (F), including why it applies to the whole module before passing to its reduced layers. Let $S$ be the effective complex coefficient algebra, possibly enlarged by the invertible parameter $c$. Put $d=c^{-1}$, $c_0\in\Omega^\times$ and $d_0=c_0^{-1}$. Write $X(g)$ for the total matrix over $S$ and $X_0$ for its proposed value over $\Omega$. Let $B$ be the subalgebra of functions $G\to S$ generated by the matrix entries of $X$ and the two constant functions $c,d$. Every linear coordinate of $X$ lies in $B$ by expansion in a basis. Use the actual $B$-action on the extended sections, written $r:B\to\operatorname{End}_\Omega M$. The argument works for any such complex algebra action. Define a subspace $P\subset M$ as the sum of the images of
$$
       r(c)-c_0,\qquad r(l(X))-l(X_0)
       \quad(l\in\operatorname{End}_{\mathbf C}(V)^*).
$$
Here scalar terms denote scalar operators. A coordinate basis gives the same sum since both terms of each difference depend linearly on $l$. For the unit symbol the first difference vanishes.

Call the pair $(b,z)$ with $b\in B$, $z\in\Omega$ compatible if $r(b)m-zm\in P$ for every $m$. Such pairs form a complex subalgebra of $(G\to S)\times\Omega$. Scalars act diagonally and the sum rule is immediate. For two compatible pairs $(b,z),(b',z')$, write
$$
   r(bb')m-zz'm =
   (r(b)r(b')m-zr(b')m)+z(r(b')m-z'm).
$$
Each term belongs to $P$. This argument uses no invariance of $P$ under the whole action. The inverse parameter also gives a compatible pair, since
$$
   r(d)m-d_0m=-d_0\big(r(c)r(d)m-c_0r(d)m\big).
$$
Both identities also hold if $M=0$.

For a matrix family and a matrix over $\Omega$, require compatibility of the pairs obtained from all linear coordinates. This condition passes to sums, differences, multiplication by a compatible scalar pair and fixed complex linear maps by applying the corresponding operations on coordinates. A common constant matrix satisfies it by the complex scalar condition. For multiplication use a basis $(e_i)$ of the matrix algebra and dual basis $(e_i^*)$. The identity
$$
        l(XY)=\sum_i e_i^*(X)\,(l\circ L_{e_i})(Y),
        \qquad L_{e_i}(Z)=e_i Z,
$$
follows by expanding the first matrix. Apply the same finite identity on both sides. It proves compatibility for ordered products and hence by induction for powers, starting with the constant identity matrix. In particular no exchange of noncommuting matrices is required.

Let $u$ be the universal middle matrix in the effective ring. By [CF1](compact-generation.md#cf1-the-effective-matrix) a positive power of $u$ vanishes in this ring. Take $n$ at least this exponent and an exponent killing the middle value $u_0$. Then $u^n=u_0^n=0$. In the split frame both cross products of $a$ and $j(u)$ vanish. The $(2n+1)$-st power of $ca+j(u)$ is therefore $c^{2n+1}a$, using $a^3=a$ and multiplicativity of $j$. Conjugation preserves this equality, and the same computation applies to the point over $\Omega$. Thus $d^{2n+1}X^{2n+1}=q$ and $d_0^{2n+1}X_0^{2n+1}=q_0$. The pairs of their coordinates are compatible. In particular all images of $r(l(q))-l(q_0)$ lie in $P$. This proves recovery for the actual grading even if the ring has nilpotents. It also applies to a zero middle space and to a conjugate split point, since the calculation of powers at the point commutes with conjugation.

[ACPI29–33](../VERIFICATION.md) give [the common odd power](../../../CombUnipotent/LeviExtension/PairedSymbolPower.lean), [the effective Witt relation on every module vector](../../../CombUnipotent/LeviExtension/WittRelationRange.lean) and [the general quotient comparison](../../../CombUnipotent/LeviExtension/FibreInducedIsomorphism.lean). Its image and kernel hypotheses must still be verified on the sections in (F).

The split [unit](../../../CombUnipotent/LeviExtension/WittUnitRelations.lean) and [Laurent](../../../CombUnipotent/LeviExtension/WittLaurentRelations.lean) conclusions are ACPI35 in the [ledger](../VERIFICATION.md). ACPI34 and ACPI36–38 give the abstract span calculation, extended action, stability criterion and pointwise orbit identity. ACPI39–42 compute the [parameter kernel](../../../CombUnipotent/LeviExtension/LaurentParameterKernel.lean) for a direct sum, the [grading criterion](../../../CombUnipotent/LeviExtension/StableGradingKernel.lean) on covariants and [scalar cancellation](../../../CombUnipotent/LeviExtension/StableResidualRegular.lean) after base change.

The [unit quotient](../../../CombUnipotent/LeviExtension/SplitUnitSymbolQuotient.lean) now follows for the cover, subgroup and regular action in that theorem. Generator covariance gives stability, and evaluation at the identity is onto. The grading relations contain its kernel. The remaining relations evaluate to precisely the middle relations by restriction of coordinates along the Witt lift. Thus the isomorphism sends every quotient class to its evaluated class, including when the middle module is zero. No equality of cycles or wavefront hypothesis enters this argument.

For the Laurent family, [finite support](../../../CombUnipotent/LeviExtension/LaurentSectionSupport.lean) and the [coordinate isomorphism](../../../CombUnipotent/LeviExtension/LaurentSectionIdentifySingle.lean) hold for coefficientwise intertwining. For the [degreewise action](../../../CombUnipotent/LeviExtension/LaurentCovariantCoefficients.lean) this gives an isomorphism on the regular covariants themselves. The two parameter shifts and the [Laurent entry](../../../CombUnipotent/LeviExtension/LaurentCovariantEntry.lean) preserve a section module with these pointwise coordinates, using the classical cover, the slice condition and stability of the unit sections for the entry. The [kernel inclusion](../../../CombUnipotent/LeviExtension/LaurentActualKernel.lean) is now proved on the Laurent sections. The [split quotient](../../../CombUnipotent/LeviExtension/SplitSymbolQuotient.lean) constructs both the coefficient isomorphism and the stable symbol action, identifies the image of all relations and proves (F) for every representative. The explicit inputs are the adapted slice, nilpotence on the support, a nilpotent middle value, a nonzero parameter, a classical cover, the subgroup and compact containment, a regular representation and its intertwining on middle coordinate generators. The field need only extend the complex numbers for this comparison. No dimension or nonvanishing hypothesis on the middle fibre is used. The unit result alone does not yield local lengths or an associated cycle.

**Why the target acts on these sections.** Here $A$ is the algebra of orbit functions, $R$ is the full coordinate algebra of the cover and $S$ is the effective algebra of endomorphisms of $N$ (or its Laurent extension acting on Laurent coefficients). Both $A$ and $R$ consist of scalar functions. Fix the $A$-submodule $F$ of regular covariants in all functions. For any subalgebra $B$ of the $S$-valued functions preserving $F$, use the same set of functions for the $B$-module. The additive operations and complex scalars are unchanged. In fact the constant function with value $z1_S$ acts by $z$ at every point. For stability under a generated algebra it suffices to test its generators. Constants preserve $F$ by complex linearity, a sum acts by the sum and a product acts by successive application. These arguments also work on the zero module.

Take $B$ generated by the entries of the total symbol and the two scalar parameters. We check regularity first. For a fixed $b$ in $S$ multiplication by $b$ preserves regular functions. It carries constant vectors to constants and commutes with sums and multiplication by scalar functions in $R$. For any matrix $T$, the functions $g\mapsto l(gTg^{-1})$ are regular. The two matrix factors are regular since inversion on the image is the adjoint for the fixed form. For a pure tensor $b\otimes T$, multiplication by a coordinate of its conjugate therefore preserves regularity, as a product of the two actions just checked. Every tensor is a finite sum of pure tensors. This proves regularity for the actual total symbol, including all nilpotent coefficients.

For covariance write $j$ for the middle inclusion and $D(h)=\rho(h^{-1})$. An element $h$ in the Levi preserves all three Witt summands and fixes the grading. Thus $\operatorname{Ad}(h)j=j\operatorname{Ad}(h_m)$, where $h_m$ is its restriction to the middle. The action of a linear generator on the graded source satisfies
$$
 D(h)(X_b n)=X_{b\circ\operatorname{Ad}(h_m)}D(h)n.
$$
Indeed move $h^{-1}$ past a Lie algebra operator before passing to the next filtration quotient. The trace identification changes the argument of the linear coordinate by $\operatorname{Ad}(h_m)$. The linear factor commutes with this middle operator. At $g$ use $b=l\circ\operatorname{Ad}(g)\circ j$ in this identity. The grading term is unchanged at $gh$ and the middle term has just the indicated transformation. The parameters act by Laurent shifts, which commute with $D(h)$ coefficient by coefficient. This proves stability for the generating entries and parameters, hence for $B$.

**The coefficient action on extended sections.** Here are the maps implicit in (F). For a complex algebra $B$ acting complex linearly on $F$, extend multiplication by $b$ to
$$
  r_\Omega(b)(z\otimes f)=z\otimes bf .
$$
Balancing holds since $b$ commutes with complex scalars. This is $\Omega$-linear. Checking on pure tensors shows that $r_\Omega$ is a complex algebra map, so restriction of scalars gives the $B$-module used in the comparison of pairs. Complex scalars from $B$ and $\Omega$ agree and the $B$-action commutes with $\Omega$. For any complex linear evaluation $e:F\to N$, its extension takes $r_\Omega(b)(z\otimes f)-w(z\otimes f)$ to $z\otimes e(bf)-wz\otimes e(f)$. This identity holds before taking any quotient.

For the grading, let $l_i(A)=B_V(Ai_1,i_2)$ for $i=(i_1,i_2)$, using the defining bilinear form $B_V$ of $V$. Its value on $gag^{-1}$ is the orbit entry at $g$ by the isometry identity, with value $l_i(a)$ at one. Thus multiplication by the recovered grading coefficient on a section agrees pointwise with scalar multiplication by that orbit entry. This uses $l_i(1\otimes gag^{-1})=l_i(gag^{-1})\,1$ in the effective ring and the scalar tower on $N$. On extending scalars, subtracting $l_i(1\otimes a)$ gives exactly the extension of multiplication by the orbit entry minus its value at one. Consequently the grading inclusion applies to all images in (E).

For the middle entries put $D_b n=X_b n$ for a linear form $b$ on the middle matrix space, where $X_b$ is the corresponding generator of its polynomial presentation. At one the identity for the unit symbol gives
$$
 e(l(x)f)=l(a)e(f)+D_{l\circ j}e(f).
$$
For the Laurent symbol the first summand has the extra factor $s$. In either case the point value at $c_0a+j(y_0)$ is $c_0l(a)+(l\circ j)(y_0)$, by linearity on each tensor factor. The grading summands cancel after evaluation, leaving precisely $(1\otimes D_{l\circ j}-(l\circ j)(y_0))e_\Omega$. The parameter equation evaluates to zero. Therefore omitting this generator does not change the image span, even if the other index set is empty. This gives the stated intertwining for (F), independently of any rank identity.

**The Laurent module and the order of scalar extension.** Write $C=\mathbf C$ and $R=\mathbf C[\mathfrak p']/\operatorname{Ann}N$. The Laurent coefficient space is
$$
 N_L=R[s,s^{-1}]\otimes_R N.
$$
There is a complex linear isomorphism from $N_L$ to the direct sum of copies of $N$ indexed by $\mathbb Z$. It sends $(\sum_i r_i s^i)\otimes n$ to the sequence $(r_i n)_i$. The formula respects balancing because $(r_i r)n=r_i(rn)$. Its inverse takes $[i,n]$ to $s^i\otimes n$. Composing on a single term gives the identity, and composing on a pure tensor gives $\sum_i s^i\otimes r_i n=\sum_i r_i s^i\otimes n$. The two parameters shift indices by $1$ and $-1$. A polynomial from the middle acts on each coefficient by its residue in $R$. This includes the zero ring, where $N=0$.

The action of $H$ on $N_L$ applies its given action on $N$ separately in each degree. This definition is complex linear even when the action on $N$ moves the elements of $R$. Right covariance therefore holds if and only if it holds on every coefficient. To check **uniform** finite support, write a regular function with values in $N_L$ as $\sum_{j=1}^m a_j(g)v_j$ with the $a_j$ regular scalars and the $v_j$ fixed elements of $N_L$. Such a presentation follows from the definition of the span of the constant sections. All exponents lie in the finite union of the supports of the $v_j$, independently of $g$. Each coefficient is a finite sum of regular scalars times fixed elements of $N$. Conversely, any finite tuple of regular covariants gives such a function by applying the single-degree inclusions and adding. These two maps are inverse by evaluation on each argument and each degree. Thus $F(N_L)$ is canonically $\bigoplus_{i\in\mathbb Z} F(N)$.

Extend this identification over $C$, using $\Omega\otimes_C F(N_L)$. In one direction $z\otimes(f_i)_i\mapsto (z\otimes f_i)_i$ is balanced over $C$. In the reverse direction use the scalar extensions of the single-degree inclusions and add the finitely many outputs. Both compositions fix pure tensors in a single degree, which span the corresponding spaces. No map from $R$ to $\Omega$ has been chosen. In particular evaluation at a nonzero $c_0\in\Omega$ applies to the exponent of $s$ and leaves the action of the middle coordinates on $\Omega\otimes_C N$ intact.

**Removing the parameter relations.** Write $F=F(N)$. Evaluation at $c_0\ne0$ is onto by constant sections. For $i>0$ use
$$
 s^i-c_0^i=(s-c_0)\sum_{r=0}^{i-1}s^{i-1-r}c_0^r,\qquad
 s^{-i}-c_0^{-i}=-s^{-i}c_0^{-i}(s^i-c_0^i).
$$
Subtract the evaluated section term by term. This proves equality of the kernel with the parameter relations. Since the total entries use only multiplication by $s$ and operators on the coefficients, evaluation takes those entries to the corresponding entries with parameter $c_0$. In the unit model one starts directly with $c_0=1$.

**The shift calculation in coordinates.** For an arbitrary $\Omega$-space $U$ write $[i,u]$ for the finitely supported sequence with $u$ at $i\in\mathbb Z$ and zero elsewhere. Let $S[i,u]=[i+1,u]$ and $v[i,u]=c_0^i u$, with $c_0\ne 0$. These formulas extend linearly by finite summation. They give $vS=c_0v$ on each summand, hence on every sequence, and $v[0,u]=u$. Modulo the image of $S-c_0$, the equality $[i+1,u]=c_0[i,u]$ gives $[i,u]=c_0^i[0,u]$ by forward induction for nonnegative $i$ and multiplication by $c_0^{-1}$ at each backward step. Only equalities in the quotient vector space are used. No stability of this image under an additional operator is required. Thus $x$ is congruent to $[0,v(x)]$ and $\ker v=\operatorname{im}(S-c_0)$.

For a linear map $L$ on the coefficients the entrywise map $L_*[i,u]=[i,Lu]$ satisfies $vL_*=Lv$. For the grading operator $A$ and the middle operator $B$ the total entry is $SA_*+B_*$. It descends to $c_0A+B$ under $v$, by the two identities just proved. Subtract the prescribed scalar in both spaces. The parameter contributes zero after applying $v$. Conversely constant sections lift every generator on the specialized side. The kernel and image computations therefore identify the two quotients on representatives, including infinite-dimensional $U$ and $U=0$.

Here is the linear algebra for both quotients. Let $e:M\to Z$ be a surjective linear map, $P$ a subspace containing its kernel and $R=e(P)$. The map $M/P\to Z/R$ induced by $e$ is well defined and onto. If $e(m)\in R$, choose $p\in P$ with $e(m)=e(p)$. Then $m-p\in\ker e\subseteq P$, so the induced map is injective. If $P$ is generated by the images of a family of operators $A_i$, possibly together with $\ker e$, and $eA_i=B_i e$, then $R=\sum_i\operatorname{im} B_i$. Indeed the image of $A_i$ maps into that of $B_i$, and every $B_i z$ is the image of $A_i m$ for a lift $m$ of $z$. This argument applies to any index set, including the empty one.

**The two evaluation maps and the kernel of their composite.** For a linear form $l$ on ambient matrices put
$$
 A_l f(g)=l(gag^{-1})f(g),\qquad
 C_l f(g)=D_{l\circ\operatorname{Ad}(g)\circ j} f(g).
$$
The first is an orbit function times a section. The second is the difference of the unit entry and the first operator, so preserves the same regular covariants. On a single degree the total Laurent entry acts by $[i,f]\mapsto [i+1,A_lf]+[i,C_lf]$, by multiplication on $N_L$. Thus on extending scalars it intertwines $v$ with $c_0(A_l)_\Omega+(C_l)_\Omega$. A recovered grading entry, having no Laurent variable, intertwines $v$ with $(A_l)_\Omega$. These assertions follow first on the complex single terms, then on their scalar multiples, which span. The parameter intertwines with $c_0$. The identity $e_\Omega (C_l)_\Omega=(D_{l\circ j})_\Omega e_\Omega$ is evaluation at one extended from pure tensors.

Let $P$ be the full subspace of relations before evaluating the parameter. For the unit case use $v=1$ and $c_0=1$. Both $v$ and $e_\Omega$ are onto, the second by the [surjectivity theorem for covariants](../../../CombUnipotent/LeviExtension/CovariantSurjective.lean) and extension of scalars as above. The kernel of $v$ lies in $P$ by the shift calculation. By the grading recovery, $P$ contains the image of every recovered grading operator minus its value on $a$. Applying $v$ and using surjectivity puts the image of $(A_{l_i}-l_i(a))_\Omega$ inside $v(P)$ for every bilinear entry $i$. These images sum to $\ker e_\Omega$ by (E). For any $x$ killed by $e_\Omega v$, choose $p\in P$ with $v(p)=v(x)$. Then $x-p\in\ker v\subseteq P$, and hence $x\in P$. This proves the kernel inclusion directly, without requiring the specialized coefficients to define a complex point.

Distinguish the **operator** $D_b$ on $N$ from the **scalar** $b(y_0)$ obtained by extending the linear form $b$ to the specified geometric point. With $b=l\circ j$, the image under $e_\Omega v$ of the total entry difference on $x$ is
$$
 \big(c_0 l(a)+(D_b)_\Omega\big)e_\Omega v(x)
 -\big(c_0 l(a)+b(y_0)\big)e_\Omega v(x)
 =\big((D_b)_\Omega-b(y_0)\big)e_\Omega v(x).
$$
The second summand uses the scalar point calculation alone. The first uses the action on the actual coefficient module. In particular no reduction modulo its nilradical was made. The image of the parameter difference vanishes. Surjectivity of the composite and of restriction $l\mapsto l\circ j$ therefore give the full middle relation subspace.

To verify the last surjectivity assertion, for a middle coordinate $b$ use the linear map $p$ restricting an operator on $V$ to the middle summand and projecting its image back onto that summand. Since $pj=1$, one has $b=(b\circ p)\circ j$. The two sets of images consequently generate the same subspace. The preceding quotient argument proves (F) on representatives. On a translated split point use the same proof after changing the frame, with the linear forms precomposed by conjugation. Invertibility of conjugation gives all the linear forms again. In particular this comparison is on modules and commutes with maps of coefficients. It applies when the residual space is zero and when the grading has no middle block.

**Moving the relations through an extension-valued cover point.** Let $A\subseteq\mathbf C^G$ be the coefficient algebra and $\chi:A\to\Omega$ an algebra map. For an $\Omega$-vector space $Z$ we use the evaluation
$$
  E^Z_\chi:\operatorname{Reg}(G,Z)\to Z,\qquad
  \sum_i a_i z_i\longmapsto\sum_i\chi(a_i)z_i .
$$
This is the previously constructed complex evaluation into $\Omega\otimes_\mathbf C Z$ followed by scalar multiplication. It is well defined by injectivity of the tensor-to-functions map. It commutes with every $\Omega$-linear map. Multiplication of a regular $\Omega$-valued scalar function by a regular vector function is regular and evaluation takes the product to the product. To prove both facts, expand each of the two functions into finite sums of complex coefficient functions times constant vectors, distribute, and apply $\chi(a_i b_j)=\chi(a_i)\chi(b_j)$. This also proves $\Omega$-linearity, including the zero vector space, without choosing a basis of a field extension.

Let $T(g)$ and $U(g)$ be complex linear operators on $M$ and $Y$ with regular values on every fixed vector. Denote their operators over the point by $T_\chi$ and $U_\chi$. For any $m\in M_\Omega$ the function $g\mapsto T(g)_\Omega m$ is regular and its evaluation is $T_\chi m$. Indeed for $m=z\otimes v$ this is the regular function obtained from $T(g)v$ by $v'\mapsto z\otimes v'$. Its evaluated value is $z$ times the complex evaluation of $T(g)v$. Add pure tensors to obtain the general case. The identical argument applies to $U$.

Take $M$ to be the covariant Laurent sections, $Y$ the space of ambient matrices, $T(g)f(k)=f(gk)$, and $U(g)y=\operatorname{Ad}(g)y$. For each $x\in Y_\Omega$ and the same scalar parameter $c$, write $P_x$ for the subspace generated by the parameter difference and all differences $C_\ell-\ell(x)$, and $q_x$ for the quotient map. The entries of the Witt symbol satisfy $X(gk)=\operatorname{Ad}(g)X(k)$ by the representation law. Consequently translation commutes with the parameter and $T(g) C_\ell=C_{\ell\circ U(g)}T(g)$ on the actual module. Extend these equalities to $\Omega$. For all $m$,
$$
 q_x T(g)_\Omega (C_\ell)_\Omega m
   =\ell_\Omega(U(g)_\Omega x)\;q_x T(g)_\Omega m .
$$
The linear functional in the relation at $x$ is the complex functional $\ell\circ U(g)$. The two sides are regular functions of $g$ by the preceding calculation. Evaluate at $\chi$ using compatibility with products and with $q_x$. This puts the translate of every entry difference based at $U_\chi x$ in $P_x$. The parameter identity gives the remaining generator. Hence $T_\chi P_{U_\chi x}\subseteq P_x$. Repeat the argument for $g\mapsto g^{-1}$ with $U_\chi x$ as the base point. Both pairs of evaluated operators are inverse, by regular composition applied to the pointwise identities. This proves equality of the full relation subspaces. The induced quotient equivalence sends each class to the class of its translate. Composing with (F) gives the desired evaluation on a conjugate point. No integral over $\Omega$, reducedness of the module, or nonzero rank was used.

**Applying the translation.** For the translated point $x_0=g_0(s_0a+j(y_0))g_0^{-1}$ use the left translation $f(g)\mapsto f(g_0g)$ constructed above, extended degree by degree. Its inverse is translation by the inverse element. Since $x(g_0g)=\operatorname{Ad}(g_0)x(g)$, it intertwines the parameter unchanged and the entry for $l$ with the entry for $l\circ\operatorname{Ad}(g_0)$. The same substitution holds at the prescribed point. This linear change of coordinates is invertible over $\Omega$. To compare with the original complex set of generators, expand each new form in a complex dual basis with coefficients in $\Omega$. The operators and their point values are linear in the form, so this gives the same span over $\Omega$. Applying the inverse change gives equality of relation subspaces under translation. Explicitly the isomorphism evaluates a section at $g_0$ after specialization. The stabilizer equals $g_0 H_{y_0} g_0^{-1}$ since the same polynomial recovers $g_0ag_0^{-1}$ from $x_0/s_0$. Its action is the transported fibre action by (E). The two lifts of a frame differ by a central element acting on the value, so give equal dimensions.

**Evaluation of translated Laurent representatives.** Let $F=F(N)$ and $M=F(N_L)$. Denote the two left translations by $T^F(g)$ and $T^M(g)$. Write $L_i f=J^{-1}(\delta_i f)$. This is a complex linear map. At $k$ the value of $T^M(g)L_i f$ is the single with coefficient $f(gk)$. Hence
$$
 T^M(g)L_i=L_i T^F(g).
$$
Evaluation of regular vector functions commutes with $L_i$ after scalar extension. Therefore
$$
 T^M_\chi(z\otimes L_i f)=(L_i)_\Omega T^F_\chi(z\otimes f).
$$
The identity $v_c(L_i)_\Omega w=c^i w$ follows on pure tensors from the Laurent formula and then on all vectors by additivity. Composing the translated relation-space equivalence with (F) takes a single to
$$
  [c^i z E_\chi(f)]\quad \text{in }N_\Omega/(y-y_0)N_\Omega .
$$
Indeed evaluation at the identity of $T^F_\chi(z\otimes f)$ is $z E_\chi(f)$, so the formula follows before passing to the middle quotient. This proof works for negative degrees and the zero coefficient space. Only the prescribed nonzero parameter is used. No basis of the extension field is involved.

The [Lean comparison](../../../CombUnipotent/LeviExtension/PuncturedTranslatedQuotient.lean) at `e173e1424` proves this for any character of the full cover coefficient ring over the extension field. It assumes the compact section, coefficient action and generator hypotheses of the split comparison. It constructs the grading identification and proves equality of the entire relation image. The [relative tensor isomorphism](../../../CombUnipotent/LeviExtension/PuncturedFibre.lean) at `3be2dc7f9` and [support converse](../../../CombUnipotent/LeviExtension/PuncturedFibreSupport.lean) at `6f48cfa70` give the remaining punctured fibre calculation under these hypotheses. The converse uses an algebraically closed extension. The applications to the localized axes still require separate rank and length arguments.

**Recovering the relative tensor product.** Let $B$ be a commutative complex algebra generated by $b_i$, let $M$ be a $B$-module with its compatible complex action, and let $\chi:B\to\Omega$ be a complex algebra homomorphism. Equip $\Omega$ with this $B$-algebra structure. Put $W=\Omega\otimes_{\mathbf C}M$. Let $P$ be the $\Omega$-span of all $b_i w-\chi(b_i)w$ in $W$, where the first action is extension of the action on $M$. The generator family can be arbitrary. There is a canonical equivalence
$$
       W/P \simeq \Omega\otimes_B M,\qquad [z\otimes m]\mapsto z\otimes_B m.
$$
Indeed $m\mapsto 1\otimes_B m$ is complex linear by the two scalar towers. Extend it $\Omega$-linearly to $W$. On a pure tensor, the difference for every $b\in B$ maps to zero by balancing over $B$. By additivity this holds on every extended vector. The kernel therefore contains $P$, and the map descends to the quotient.

Conversely, the elements $b$ whose differences on all of $W$ belong to $P$ contain the stated generators and the complex scalars. They are closed under addition. For a product $bd$ use
$$
 (bd-\chi(bd))w=(b-\chi(b))dw+\chi(b)(d-\chi(d))w.
$$
Generation gives the assertion for all $b$. In particular $m\mapsto[1\otimes m]$ is $B$-linear for the restricted $\Omega$-action. Its extension over $B$ sends $z\otimes_B m$ to $[z\otimes m]$. The two composites are identities, by induction on tensors, using quotient induction on the left. This argument works with arbitrary coefficient modules and preserves all nilpotent structure. In applications to the coordinate space one takes the polynomial algebra on the entries and, for the total symbol, the parameter. Its map into the coefficient algebra sends a variable to its action coefficient, and the character sends the variable to the given value. The extended action agrees with this coefficient on pure tensors and hence on all tensors. Thus the two defining spans agree without requiring the point to give a character of the effective image beforehand.

**Lifting the grading character.** The following argument obtains the required cover point over an algebraically closed extension without choosing a new compact form over that field. Suppose $A,B$ are commutative complex algebras, $B$ is of finite type over $\mathbf C$, and $i:A\to B$ has a unital complex linear retraction $r$ satisfying $r(i(a)b)=a r(b)$. Given $\chi:A\to\Omega$, give $B$ and $\Omega$ their indicated $A$-algebra structures. Then $\chi r$ is $A$-linear. Its extension
$$
       \Omega\otimes_A B\longrightarrow\Omega,\qquad
       z\otimes b\longmapsto z\chi(r(b))
$$
takes the unit to $1$. Thus $\Omega\otimes_A B$ is nonzero. A finite set of complex algebra generators for $B$ also generates it over $A$, so the tensor algebra is of finite type over $\Omega$. Take a maximal ideal. The quotient is a field generated by finitely many elements as an $\Omega$-algebra, hence finite over $\Omega$. Its embedding into the algebraically closed field $\Omega$ gives a character of the tensor algebra. Restriction to $1\otimes B$ extends $\chi$, because $1\otimes i(a)=\chi(a)\otimes1$.

Apply this with the orbit algebra of the grading and the full cover coefficient ring. Inclusion follows from the matrix coefficient formulas. For the retraction use the right Levi mean, which sends every regular coefficient to the orbit algebra and fixes constants. Each orbit function is invariant under right translation by $H$ since $H$ fixes the grading. This pulls it out of the mean and gives the module identity. The cover ring is generated by the finitely many defining matrix coefficients and the two vacuum coefficients. In particular the extension is a character of the full ring, even for a cover with several components.

**Reading a scalar on a nonzero quotient.** Let $D\subseteq R\times\Omega$ be the subalgebra of compatible pairs for a proper relation space $P$. If $(0,z)$ belongs to $D$, every $z m$ is in $P$, so $z=0$. Subtracting two pairs over the same first coordinate gives uniqueness. For an algebra map $j:A\to R$, the elements $a$ admitting a pair $(j(a),z)$ form a complex subalgebra. If they include the stated generators, there is a unique value for every element of the generated algebra. The unit, addition, multiplication and scalar identities follow by uniqueness from the corresponding operations on pairs. This constructs the character without choosing a basis of the quotient.

**The tensor comparison on representatives.** Let $P$ denote the polynomial ring on the target entries together with the parameter, and $R$ the middle polynomial ring. Use their actions by the Laurent symbol and the middle coordinates and their evaluations at $(x_0,c)$ and $y_0$. Write $\lambda$ and $\mu$ for the two isomorphisms from the entry quotients to the relative tensor products. They send each pure tensor class to the same pure relative tensor. Let $p$ be the middle quotient map followed by $\mu$ and let $w$ be the translated quotient comparison. The composite $\mu w\lambda^{-1}$ is the required tensor isomorphism. The inverse image of a pure relative tensor under $\lambda$ is its class, since the forward formula has that value. The representative formula for $w$ then gives the image under $p$ of the translated evaluation. For a single of degree $i$ this is $p(c^i z E_\chi(f))$. This derivation makes no reduction to the support or to a semisimplification of the coefficient module.

**Recovery without a prescribed semisimple part.** Suppose the entry relations at $x_0$ and parameter $c_0\ne0$ give a nonzero quotient. Use the algebra of compatible pairs for its defining relation space, so a pair over the zero function has scalar zero. The entry and parameter equations give the pairs for $X$ and $c$. The inverse equation gives the pair for $d=c^{-1}$ and $d_0=c_0^{-1}$. Work in the effective coefficients, with the image $u$ of the universal middle matrix. Fix any exponent $n$ with $u^n=0$, obtained from the uniform annihilator computation. Take $l=2n+1$. Put
$$
 q_0=d_0^l x_0^l,\qquad v_0=x_0-c_0 q_0 .
$$
Pairing is stable under products and multiplication by paired scalars. The identity $d^l X(g)^l=1\otimes\operatorname{Ad}_g a$ therefore pairs the grading function with $q_0$ without any prior condition on $x_0$. Subtraction pairs $g\mapsto\operatorname{Ad}_g j(u)$ with $v_0$.

The two ordered products of the grading function and the last function vanish, since conjugation preserves products and the two ordered products vanish in the split blocks. The last function also has zero $l$-th power since $l\ge n$ and the multiplicative middle inclusion commutes with positive powers. Apply pairing to each identity. For each linear form the first coordinate is zero, hence the scalar coordinate is zero. The dual basis separates vectors. Thus $q_0v_0=v_0q_0=0$ and $v_0^l=0$. This uses only the paired equations and properness of the quotient. In particular a split decomposition of the point is never assumed. The character lifting argument identifies $q_0$ with the geometric translate of the grading.

**Recovering a translate from its readings.** Write $C$ for the full coefficient ring and $a$ for the grading. For each linear form $\ell$ write $f_\ell(g)=\ell(\operatorname{Ad}_g a)$. Regularity of the conjugation family gives $f_\ell\in C$. It is invariant on the right by the stabilizer since $\operatorname{Ad}_{gh}a=\operatorname{Ad}_g a$ there. As $a$ commutes with the real structure, the stabilizer invariant calculation puts $f_\ell$ in the orbit algebra. If the entries of $q_0$ are paired with those of $q(g)=\operatorname{Ad}_g a$, the character from compatible pairs takes $f_\ell$ to $\ell_\Omega(q_0)$, by reading the pair with $\ell$. This holds for all linear forms, even when the entry generators are redundant. Extend this character to $\chi$ on $C$ by the mean construction above. On a pure tensor, the extended operator $U_\chi$ applies regular vector evaluation to the conjugation family and multiplies by the tensor coefficient. Reading the result commutes with evaluation. Indeed, postcompose with $\ell$, regard the resulting scalar function as $f_\ell$ times the constant one, and use the pure evaluation rule. Thus $U_\chi(1\otimes a)$ and $q_0$ have identical readings. Extension of a dual basis separates these tensors.

Conjugation evaluated at $\chi$ preserves multiplication. To see this, for two regular algebra-valued functions first fix the second and use induction on the first in the span of constants over $C$. For a constant first factor, postcomposition by left multiplication commutes with vector evaluation. For sums use distributivity. For a scalar function times a vector function use the scalar evaluation identity and centrality. Apply the result to the two conjugation families. The multiplication rule on arbitrary tensors follows by additivity in each variable from the pure formula, and the constant identity family gives the unit formula. Consequently all polynomial relations can be transported by this operator and its inverse.

**The middle corner.** In Witt coordinates write $i:W\to V$ for the middle inclusion and $\pi:V\to W$ for its coordinate projection. Then $\pi i=1$, the lift is $j(y)=iy\pi$ and the compression is $r(T)=\pi T i$. In particular $rj=1$. The grading acts by $1,0,-1$ on the three blocks, so $p=i\pi=1-a^2$. Direct multiplication gives $j(r(T))=pTp$. All of these equalities extend to $\Omega$ by checking them on pure tensors and using additivity. If $aT=Ta=0$ in the extended algebra, then $pT=T=Tp$, so $T=j(r(T))$. The lift is injective by the left inverse. If $T$ is nilpotent, take a positive exponent annihilating it. The lift of this power of $r(T)$ is the same power of $T$, hence zero. Injectivity gives nilpotence of the compression. This argument does not require a nonzero middle space or a unital lift.

For the residual $v_0$ pull back by the inverse of $U_\chi$. Its two products with $1\otimes a$ vanish by the two ordered identities after applying the injective multiplicative operator $U_\chi$. A power of the pullback vanishes for the same reason. Compressing it gives a nilpotent middle value $y_0$. Then $x_0=U_\chi(c_0(1\otimes a)+j(y_0))$ by linearity. Thus a proper entry quotient supplies the translate needed for the punctured comparison.

**Exact support at invertible parameter.** The regularity and generator conditions give a stable Laurent section module independently of a point. For instance obtain the stability proof by applying the split comparison at the zero middle value, which is nilpotent even in dimension zero. Fix any $x$ over an algebraically closed extension and $c\ne0$. If the total relative tensor is nonzero, the polynomial fibre comparison makes its entry quotient nonzero. Its relation submodule is therefore proper. The preceding graph, power and compression steps produce a character $\chi$ and a nilpotent $y$ with $x=U_\chi(ca+j(y))$. The relative tensor comparison at this translate identifies the two tensor products, so the middle relative tensor is nonzero. Conversely a single such pair with nonzero middle tensor makes the total tensor nonzero by the same isomorphism. Both directions use the actual module actions. Proof irrelevance identifies the actions constructed by different proofs of stability, since stability is a proposition for the same module and coefficients. In particular there are no further points of support. This is a fibre calculation. It does not equate a fibre dimension with a local length on a nonreduced component.

**Comparison with the frame description.** The character argument above avoids a choice of a matrix representative. The frame argument below describes the same punctured support in the matrix model of C5.

Conversely, let $\Omega$ be algebraically closed and suppose the left side is nonzero at an arbitrary $x_0$ of the target slice. Use the same $l$ large enough to kill $y$. On this quotient $q$ acts by $q_0=(x_0/s_0)^l$ and $v=x-s_0 q$ acts by $v_0=x_0-s_0q_0$. The identities
$$
 q^3=q,\qquad\operatorname{tr}(q^2)=2\kappa,\qquad
 qv=vq=0,\qquad v^l=0
$$
hold as operator matrices. Therefore the identical equations hold over $\Omega$, since the scalar action on a nonzero vector space is faithful. Both values lie in the slice by the linear equations on $q$ and $v$. The two opposite eigenspaces of $q_0$ are paired, have dimension $\kappa$ and are exchanged by $L$. On the positive eigenspace the form $B(L-,-)$ has symmetry $\epsilon\eta$ and is perfect. Choosing paired bases or normalizing symmetric lines over $\Omega$ as in C5 identifies this grading with $a$ under a $K(\Omega)$-frame. On the kernel use the residual grading dimensions and the same isometry argument. A required determinant root exists in $\Omega$. Now $q_0v_0=v_0q_0=0$ puts $v_0$ entirely on the middle. Formula (F) applies and forces $y_0$ into the support. This proves both inclusions for the punctured support, including all components.

## CFM5. Recovering a complex rank on a formal path

Take $Y'=\overline{\mathcal O'}\cap\mathfrak p'$ and a finite equivariant module $N$ killed by its reduced ideal, with locally algebraic action of $H$. For a corrected graph of [D3](signed.md#d3-deformations-inside-the-cartan-slice) use $\Omega=\overline{\mathbf C((s))}$, with $s_0$ the image of the formal parameter. The orbit type of the residual $y_0$ is read from the signed dimensions of the bottom spaces. If it is a top type $E$, choose a complex representative $e$ for that type. The chain construction of [G1](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces) and the congruences in [D1](signed.md#d1-the-sign-convention) work over $\Omega$. They give a grading-preserving isometry carrying $e$ to $y_0$. Its lift belongs to $H(\Omega)$ by extending on the outer blocks and choosing a determinant root if necessary. Covariance now identifies the right side of (F) with
$$
                   \Omega\otimes_{\mathbf C} (N/\mathfrak m_eN).
$$
Indeed translation by this lift sends the ideal of the first point to that of the second, and quotient by the first ideal commutes with extending scalars. A basis remains a basis after extension. The fibre dimension in (F) is therefore exactly the rank on $E$, including rank zero. Extension from $\mathbf C((s))$ to $\Omega$ also preserves that dimension, so the same number is obtained over the transverse field.

**The complex middle point and change of field.** Let $A$ be a commutative complex algebra, $N$ an $A$-module with the compatible complex structure, and $u:A\to\mathbf C$ a complex algebra map. Let $\Omega$ be a field over $\mathbf C$ on which $A$ acts via $u$. Write $I=\ker u$ and $q:N\to N/IN$. There is a natural isomorphism
$$
  \Omega\otimes_A N \simeq \Omega\otimes_{\mathbf C}(N/IN),
   \qquad z\otimes n\longmapsto z\otimes q(n).
$$
Indeed $a-u(a)1$ lies in $I$, so $q(an)=u(a)q(n)$. Consequently $n\mapsto 1\otimes q(n)$ is $A$-linear when the scalars on the target act through $\Omega$. Extend this map $\Omega$-linearly. In the reverse direction $n\mapsto1\otimes_A n$ is complex linear by the two tower laws. It kills $an$ for $a\in I$ by balancing, and then all of $IN$ by addition. Thus it descends through $q$ and extends over $\Omega$. The two composites fix pure tensors, using surjectivity of $q$ for the second composite. This proves the isomorphism without a finite generation or nonvanishing assumption.

For the middle polynomial algebra take $u$ to be evaluation at a complex endomorphism $e$. Every linear coordinate of $1\otimes e$ is the image of its value at $e$, so the evaluation algebra at this point is precisely the one just considered. Its complex quotient is the fibre at the maximal ideal of $e$. A complex basis extends to an $\Omega$-basis. In particular, on a finite reduced orbit layer, the dimension over $\Omega$ is the complex fibre dimension. This last comparison concerns one reduced layer. The length of a thickened generically supported module requires the sum over its layers.

**Changing the middle point by a geometric group element.** Write $Y=\operatorname{End}_{\mathbf C}(W)$ and $A$ for a coefficient algebra of functions on a set $H$. Suppose $D_h$ acts linearly on $N$ and $R_h$ on $Y$, regularly on each vector, and
$$
 D_h(X_b n)=X_{b\circ R_h}D_h n
$$
for every linear coordinate $b$. Let $T$ and $U$ be the operators obtained by evaluating $D$ and $R$ at one character $A\to\Omega$. Write $L_x$ for the span of $X_b m-b(x)m$ in $\Omega\otimes N$, and $q_x$ for its quotient map. Then
$$
 T(L_{Ux})\subseteq L_x .
$$
Indeed the generator identity extends by linearity over $\Omega$. Modulo $L_x$ it gives
$q_x(D_h X_b m)=b(R_h x)q_x(D_h m)$ for each $h$. This is an equality of finite sums of regular coefficients with vector values. Apply the character to both sides, using multiplicativity on the product. The resulting relation kills the translated generator after applying $q_xT$. Linearity deals with the whole span.

Suppose in addition there are regular pointwise inverses for both families, satisfying the same generator identity with the inverse pair. Evaluation preserves the two products with the inverses. Applying the inclusion to the inverse pair at $Ux$ maps $L_x$ into $L_{Ux}$, so the two induced maps on the quotients are mutually inverse. The previously constructed relative tensor identifications on both sides carry this equivalence to the geometric fibres. It preserves their dimensions and detects vanishing in both directions, also at $x=0$ or when $N=0$. It uses no assertion about lengths of nonreduced fibres.

**The middle representation of the Levi.** For $H\leq L$ in the cover, restriction of the defining matrices to $W$ gives linear automorphisms $r_h$. These are unique because inclusion of $W$ is injective. Restricting the two products $h h^{-1}$ and $h^{-1}h$ shows that $r_{h^{-1}}=r_h^{-1}$. Set $R_h=\operatorname{Ad}(r_h)$ and $D_h=\rho(h^{-1})$. On each vector $R_h$ is regular. In fact, lift the vector to the middle block, conjugate in the full space, then compress. The two fixed linear maps preserve regularity, and restriction sends the cover coefficients into the subgroup algebra. For any regular vector function on the subgroup its pullback by inversion is regular, by restricting the regular inverse lift. This gives regularity for $R_{h^{-1}}$, $D_h$ and $D_{h^{-1}}$ as well. The assumed generator action of the middle module is precisely the intertwining rule above. Apply the same rule at $h^{-1}$ to obtain the rule for the inverse pair. This works on the covered Levi itself, with no descent of the coefficient module or restriction on the central character.

**Nilpotence at the geometric translate.** If $u,v:H\to\operatorname{End}(W)$ are regular over a coefficient algebra $A$, their product is regular and its evaluation at $\xi:A\to\Omega$ is the product of their evaluations. Fix $v$ and use the spanning description of regular functions for $u$. A constant $u$ acts by a fixed linear map, so evaluation commutes with left multiplication by its scalar extension. Addition uses distributivity. Multiplying $u$ by a scalar coefficient multiplies both evaluations by its value under $\xi$. This proves both claims simultaneously. The constant identity evaluates to the identity, so induction gives the same assertion for all powers. If $e^n=0$ then each $\operatorname{Ad}(r_h)e$ has $n$-th power zero. Evaluating this equality proves nilpotence of the translated point. The argument also covers the zero endomorphism ring.

**Fibre formula for a translated middle representative.** Take a character $\xi$ of the Levi coefficient ring. Write $U_\xi$ for evaluation of the middle conjugations, $T_\xi$ for evaluation of the operators $\rho(h^{-1})$. For every $x$ over $\Omega$ the two relative tensors at $U_\xi x$ and $x$ are identified by sending the class of a vector $m$ in the extended module to the class of $T_\xi m$. Indeed $D_hD_{h^{-1}}=D_{h^{-1}}D_h=1$ by the representation law, and the corresponding product on the middle space is the identity by restriction. The quotient equivalence just proved applies. Composing with each of the two quotient-to-tensor maps gives the assertion, including the rule on representatives. At $x=1\otimes e$ this identifies the dimension with the complex dimension at $e$. No statement of generic freeness is needed for this change of point.

**The dimension used on a punctured orbit layer.** For $c\ne0$ and a complex nilpotent $e$ let $y=U_\xi(1\otimes e)$ for a character $\xi$ of the Levi coefficient algebra. Write $x$ for the translate of $ca+j(y)$ by a cover character $\chi$. With $P$ the polynomial ring in the target entries and the parameter and $M$ the Laurent covariant module of $N$, the calculation yields
$$
  \dim_\Omega\bigl(\Omega\otimes_{P,(x,c)}M\bigr)
     =\dim_{\mathbf C}(N/\mathfrak m_eN).
$$
Indeed the restriction of the defining matrices to the middle subspace gives regular conjugation, hence $y$ is nilpotent. Use the punctured relative tensor equivalence at $y$, then the geometric Levi equivalence and the complex point calculation. This applies to each finite reduced layer. When dimensions need not be finite the Lean statement is equality of finranks, with the explicit tensor identifications supplying the stronger information. If a signed type is absent and the complex fibre vanishes, the identifications make the geometric fibre zero.

The Lean results [middle_complex_fibre](../../../CombUnipotent/LeviExtension/MiddleComplexFibre.lean), [levi_middle_rank](../../../CombUnipotent/LeviExtension/LeviMiddleRank.lean) and [punctured_fibre_rank](../../../CombUnipotent/LeviExtension/PuncturedFibreRank.lean) apply to a specified translate. The last uses the classical cover, a subgroup of the Levi containing the real compact intersection, the middle action with regular coefficients and the coordinate covariance above, the slice condition, and nilpotent support. It does not require algebraic closure of the extension. Descending this computation to the field rank on a graph and identifying all branches with their local lengths are separate steps.

**Reading the punctured rank of D4.** Write $P$ for the polynomial ring of all matrix entries and the parameter. The affine coordinate algebra $A$ is a quotient of $P$. Let $C=A[s^{-1}]$ and let $M$ be the punctured module with its restricted actions. Let $\psi:C\to F$ be the graph character in D4 and $\Omega/F$ a field extension. Put $\chi=(F\hookrightarrow\Omega)\psi$. On $P$ and $A$ take the induced characters. Then
$$
  \dim_F(F\otimes_{C,\psi}M)
    =\dim_\Omega(\Omega\otimes_{P,\chi}M).
$$
First cancel the intermediate field in $\Omega\otimes_F(F\otimes_C M)$ by $z\otimes(t\otimes m)\mapsto zt\otimes m$. The inverse sends $z\otimes m$ to $z\otimes(1\otimes m)$. A basis extends across the field extension. Second, the relations defining $\Omega\otimes_A M$ balance every scalar in $C$. To move $a/s^n$ across the tensor, multiply by the invertible scalar $\chi(s)^n$, use the balancing identity for $a$, and cancel. Third, every $A$-scalar lifts to $P$, so balancing over $P$ already balances it. The last two isomorphisms preserve every pure tensor. This proves the equality for the very rank used in the transverse graph sum, including a zero fibre. For a polynomial graph parameter and entries specified over $\Omega$, equality of the induced character with this evaluation need only be checked on constants and the indicated coordinate generators.

**Recovering the algebra structures from a graph.** Let $F$ be the graph field, $\Omega$ an extension field and $\psi:C\to F$ its specified ring character on the localized quotient $P\to A\to C$. Compose with the field inclusion and call the resulting map $\chi$. On $C$ use $\chi$, on $A$ its restriction to $A$. On $P=\mathbf C[u,X_b]$ use evaluation at the indicated geometric point $(x,c)$. If the composite agrees with the complex structure on constants, takes $u$ to $c$ and takes each $X_b$ to $b(x)$, the composite and evaluation agree on all of $P$: a polynomial is obtained from constants and variables by addition and multiplication. Thus both scalar towers commute. The comparison of ranks just proved applies to the evaluated polynomial module. In particular it does not require picking a completion of the graph field or an isomorphism of the localized modules as an extra input.

**The affine image and the punctured scalar algebra.** Let $u:G\to S\otimes X$ be the total matrix, let $c,d\in S$ with $cd=1$, and let $B$ be the subalgebra of functions $G\to S$ generated over $\mathbf C$ by the matrix entries, $c$ and $d$. Let $P$ have one variable $T$ and one variable for every linear coordinate on $X$. Send them to $c$ and the indicated entries. Write $f:P\to B$ for this map, $A=\operatorname{im}f$ and $s=f(T)\in A$. Then $B=A[s^{-1}]$. In fact $f(T)$ is a unit in $B$ with inverse the constant function $d$. Each generator $z$ admits an equality $zc^n=f(p)$ in the function ring. Use $n=0$ and the corresponding variable for every matrix entry and for $c$, and $n=1$, $p=1$ for $d$. Constants use $n=0$ with their constant polynomials. For witnesses $(n,p)$ and $(m,q)$ for $z,w$, take exponent $n+m$ and numerator $pT^m+qT^n$ for $z+w$, or $pq$ for $zw$. Induction on the generated subalgebra proves the assertion for all elements. Thus all powers of $s$ map to units, every element has a fraction expression, and equality in $B$ of two elements in $A$ implies equality already in $A$ by the inclusion. These are the three localization properties. This argument requires no domain or reducedness hypothesis on $S$, so it also works for the coefficient algebra of an individual layer.

**Restriction of the graph module to the polynomial algebra.** Let $f:P\to B$ be the indicated polynomial homomorphism and write $A=f(P)$. The map $P\to A$ is onto by construction. On any $B$-module $M$ use the restricted $A$-action by inclusion and the restricted $P$-action by $f$. Compatibility in the two scalar towers follows directly from associativity of the $B$-action and the equality of $f$ with the composite $P\to A\hookrightarrow B$. Let $\psi:B\to F$ be a graph character and $i:F\to\Omega$ a field extension. In $P$ use a character $\alpha:P\to\Omega$ with $i\psi f=\alpha$. If $B=A[f(T)^{-1}]$, the preceding fraction, balancing and base change arguments give
$$
 \operatorname{puncture\_rank}(M,\psi)
 = \dim_\Omega(\Omega\otimes_{P,\alpha}M).
$$
For the total symbol $f$ the localization was proved above. To apply this identity at $(x,c_0)$, check that $i\psi$ sends complex scalars to their structural images, the constant function $c$ to $c_0$ and every entry $\ell(u)$ to $\ell(x)$. Evaluation on constants and variables gives equality with $\alpha$ on the polynomial ring, including for an arbitrary extension of graph fields. No hypothesis identifying the two dimensions is required.

**Evaluation of the localized matrix action on a graph.** Put $\chi=i\psi$ for a character of the actual scalar algebra extended to a larger field. Suppose $\chi$ preserves complex constants and takes the parameter to $c_0$ and the entries of $u$ to the entries of $x$. The image of a constant polynomial under $\chi f$ is its complex scalar image, because $f$ is a complex algebra homomorphism. The image of the parameter variable is $c_0$ and the image of each matrix variable indexed by $\ell$ is $\ell(x)$ by evaluation on generators. Polynomial extensionality gives $\chi f=\operatorname{ev}_{x,c_0}$. For a Laurent parameter with $cd=1$, apply the localization of the actual affine image and the preceding restriction argument. Thus for every module, using the polynomial action by the indicated coefficient map, the rank over the graph field equals the tensor rank at $(x,c_0)$. The statement holds also if the point is outside support, with both ranks zero. It uses no equivariance and no identification of $M$ with an induced representation.

**The graph summand at a translated middle representative.** Use the actual module $M$ of Laurent covariants of a reduced middle layer $N$ and its coefficient algebra $B$. Suppose the graph homomorphism $\psi:B\to F$ has complex scalar values after embedding $F$ into $\Omega$, parameter value $c_0\ne0$ and matrix values given by
$$
 x=U_\chi\!\left(c_0a+j\big(U_\xi(1\otimes e)\big)\right)
$$
for a complex nilpotent middle point $e$, a geometric Levi character $\xi$ and a cover character $\chi$. Use the stability of $M$ under multiplication by $B$ proved in the punctured fibre comparison. The two Laurent elements $T$ and $T^{-1}$ multiply to one. By the polynomial comparison for the actual Laurent action, $\dim_F(F\otimes_{B,\psi}M)=\dim_\Omega(\Omega\otimes_{P,(x,c_0)}M)$. The right side equals $\dim_{\mathbf C}(N/\mathfrak m_eN)$ by the translated punctured tensor calculation. The restricted polynomial actions on the two occurrences of $M$ coincide on every element, since both are defined by the same Laurent coefficient map. This proves the individual graph summand without any degree of a covering map. If the fibre over $e$ is zero the summand is zero as well. Finiteness of the reduced layer over its polynomial algebra makes this an equality of dimensions in the cycle calculation.

**Images of coefficients in each transverse factor.** Write $A$ for the affine image, $C$ for its localization, $B$ for the completed coordinate algebra, $R$ for the parameter and orbit series ring and $F$ for the transverse field. Let $e:F\otimes_R B\to F^I$ be the splitting over $F$ and let $\psi_i:C\to F$ be a character supplied by that splitting. For $a\in A$ its defining identity is $\psi_i(a)=e(1\otimes a)_i$. If $a$ and $r\in R$ have the same image in $B$, balancing the tensor gives $1\otimes a=r\otimes1$. Applying the $F$-algebra map $e$ gives the constant function with value the image of $r$. Thus $\psi_i$ sends the localization element to the transverse value of the base parameter, which is nonzero when that base value is nonzero. For each complex constant, the two routes into $B$ agree by the scalar towers, and the transverse field map sends the constant to its complex image. The same identities hold after any compatible extension of $F$. This argument applies factor by factor without a hypothesis that $I$ is nonempty.

**The common section on the Cartan quotient.** In the notation of the Cartan graph length formula, write $R=\mathbf C[[w,s]]$, let $v:B\to R^I$ be the graph evaluations, $g:R\to B$ the common section and $I_0\subseteq\ker v$ the Cartan ideal. Write $w$ for the factorization of $v$ through $B/I_0$. The map $\tau:R\to F_s$ first substitutes zero for the orbit parameters and the one-variable uniformizer for $s$, then takes fractions. Its restriction to $\mathbf C$ is the structural inclusion, since substitution is an algebra homomorphism. If $a\in A$ maps to the class of $b\in B$, the defining equality in the Cartan graph length formula gives $\psi_i(a)=\tau(v(b)_i)$. For $b=g(r)$ this value is $\tau(r)$ by the section identity. In particular a scalar which agrees with the common section of a constant maps to that constant. The localization element agrees with the class of $g(s)$, hence has value $\tau(s)\ne0$. These identities persist in any extension field of $F_s$ compatible with complex scalars. No tensor splitting or graph lift must be chosen a second time.

**Scope of the rank comparisons.** [transverse_fibre_rank](../../../CombUnipotent/LeviExtension/TransverseFibreRank.lean) uses compatible actions of the presentation, quotient and localization. [total_coordinate_localization](../../../CombUnipotent/LeviExtension/TotalCoordinateLocalization.lean) constructs the localization for the effective scalar ring, and [laurent_graph_rank](../../../CombUnipotent/LeviExtension/LaurentGraphRank.lean) uses a character of that ring. [formal_graph_series](../../../CombUnipotent/LeviExtension/FormalGraphSeries.lean) and [formal_graph_coordinate](../../../CombUnipotent/LeviExtension/FormalGraphCoordinate.lean) read the values of the characters supplied by [cartan_graph_length](../../../CombUnipotent/Orbit/Eigenflag/CartanGraphLength.lean). In [D4](signed.md#d4-why-a-surviving-graph-contributes-its-source-length-once) the chart is fixed before taking individual layers. A polynomial can act by zero on a layer and have a nonzero value on a graph. In this case the graph character cannot factor through the layer's effective scalar algebra. For the computation with all graphs one must keep the character on the localized ambient chart, restrict the module action along the map into the effective algebra and use the chart presentation to compare the tensors. The next comparisons treat the ambient chart. Identification of each corrected path with its signed representative remains open.

**The ambient chart before restriction to any support.** In D4 the chart polynomial ring $A$ is chosen before fixing the reduced layer. The homomorphism $A\to D$ to the scalar ring of a particular layer can have a kernel which does not vanish on a graph. Thus a graph character need not descend to that image. Keep the graph on $C=A[1/s]$ instead. Let $\pi:P\to A$ be the surjective chart presentation by all matrix entries and the parameter, $\gamma:A\to D$ the polynomial action on a layer and $f=\gamma\pi$. Since $\gamma(s)$ is invertible, the localization gives $\bar\gamma:C\to D$ and $\bar\gamma|_A=\gamma$. On a $D$-module $M$ use the restricted actions by $\bar\gamma,\gamma,f$. The two tower identities follow on an element of $M$ by multiplying the corresponding scalars in $D$. For $\psi:C\to F$ and a field extension $i:F\hookrightarrow\Omega$, let $\alpha$ be the composite $i\psi\pi$ through $C$. Cancelling the extension of fields and balancing first through the localization and then through the quotient yields
$$
 \dim_F\!\left(F\otimes_{C,\psi}M\right)
   =\dim_\Omega\!\left(\Omega\otimes_{P,\alpha}M\right).
$$
In particular the equalities of scalar actions only concern the maps into $D$, while the graph character only uses the maps into $F$. If a polynomial acts by zero and has nonzero value at the graph then the tensor vanishes: balance that polynomial across a pure tensor and divide by its nonzero scalar value. This covers branches outside the layer without omitting them from the graph sum.

**A surjection for the ambient linear chart.** Let $U\subseteq X$ be a complex vector subspace, $E=U\times\mathbf C$, and let $b:E\to\mathbf C^\tau$ be a finite linear chart. Its polynomial ring $A=\mathbf C[Z_i:i\in\tau]$ carries
$$
 L_b(\ell)=\sum_{i\in\tau}\ell(b^{-1}e_i)Z_i
$$
for each linear functional $\ell$ on $E$. Evaluation at $b(y)$ gives $\ell(y)$ by the coordinate expansion of $b(y)$. Consequently $L_b$ preserves addition and complex scaling and gives $Z_i$ on the $i$th chart functional $\beta_i:y\mapsto b(y)_i$. Use the polynomial ring $P$ with a variable for each linear coordinate on $X$ and one parameter. Map the entry variables to $L_b$ of their restrictions to the first factor and the parameter to $L_b$ of the second projection. This map $\pi:P\to A$ is onto. Indeed, restrict $\beta_i$ to the first factor and extend that linear functional from $U$ to $X$ by a vector space complement. Then $\beta_i$ is the sum of the restriction of this extended functional and $\beta_i(0,1)$ times the second projection. Thus $Z_i$ lifts to an entry variable plus a scalar multiple of the parameter. All constants also lift, and these elements generate $A$. This uses the linear chart itself. The base point of a completion determines an ideal in $A$ and need not be the origin. No claim of injectivity of $\pi$ is needed.

**Evaluation of this presentation.** A complex linear map $d:E^*\to D$ with values in any commutative complex algebra defines chart evaluation by $Z_i\mapsto d(\beta_i)$. It sends $L_b(\ell)$ to $d(\ell)$. Indeed
$\ell=\sum_i\ell(b^{-1}e_i)\beta_i$, as follows upon evaluating both sides on each vector. Apply $d$ to this expansion. Therefore the composite from $P$ to $D$ evaluates every entry and the parameter by $d$ on their corresponding linear functions. This applies equally to a scalar algebra of functions and to an extension field.

**Factoring entry actions through the chart.** Let $\lambda:X^*\to D$ be complex linear and let $z\in D$. Assume $\lambda$ vanishes on the annihilator of $U$. Choose a linear retraction $p:X\to U$ of the inclusion, which exists because a basis of $U$ extends to one of $X$. Define
$$
 d(L)=\lambda\big(x\mapsto L(p(x),0)\big)+L(0,1)z,\qquad L\in (U\times\mathbf C)^*.
$$
Both terms are complex linear in $L$. For the second projection the first term is zero and the answer is $z$. For the first projection followed by a linear form $\ell$ on $X$, the second term vanishes and the argument of $\lambda$ differs from $\ell$ by a functional vanishing on $U$. Thus the chart evaluation defined by $d$ agrees on all entries and on the parameter with the original coefficient action. Polynomial extensionality makes the composite with $\pi$ equal to that action. Since $\pi$ is onto, the induced map on the chart ring is independent of the choice of $p$.

**Linearity of the matrix entries.** Put $D=\operatorname{target}(u,c,d)\subseteq S^G$. On a pure tensor $a\otimes x$, reading a form $\ell$ gives $\ell(x)a$. Addition and scaling of the form therefore give addition and scaling of these values. Both equalities extend to all tensors by linearity in that tensor, including the zero tensor. Apply the identities at $u(g)$ for each $g$. The inclusion $D\subseteq S^G$ is injective, so the coefficient at $\ell$ depends complex linearly on $\ell$ already in $D$. Let $w$ be this linear map. If every form vanishing on $U$ reads zero on each $u(g)$, then $w$ kills the annihilator of $U$ by pointwise equality. The converse follows by evaluating the equality $w(\ell)=0$ at each $g$. Thus the condition needed to descend the entry action is a condition on the given matrix over the coefficient ring, with no passage to its reduced quotient.

**The Witt matrix lands in the chart over the coefficient ring.** Let $U\subseteq\operatorname{End}(V)$ contain $\mathfrak p$ and let $\ell$ vanish on $U$. For any $g$ in the compact cover, conjugation by its representative preserves $\mathfrak p$. Both the grading $a$ and $j(y)$ for $y\in\mathfrak p'$ belong to $\mathfrak p$. Thus $\ell(\operatorname{Ad}_g a)=0$ and the polynomial $\ell\circ\operatorname{Ad}_g\circ j$ vanishes on $\mathfrak p'$. By the middle slice condition the latter polynomial annihilates $N$, so its image in the Laurent algebra over the annihilator quotient is zero. The extension also kills every polynomial vanishing on the entire middle endomorphism space, since these vanish on the slice. Consequently the entry formula for the Witt matrix applies. Its two terms are the parameter times the first scalar and the image of the second polynomial. Both vanish. This proves the required identity in the actual coefficient ring before taking any point values, even if the ring has nilpotents. In particular it holds for $U=\mathfrak p$.

**The two maps out of the chart.** Let $\pi$ be the surjection just constructed and $t=L_b(\operatorname{pr}_2)$. Write $L_\ell$ for the chart polynomial of the restricted matrix form. For any action $\gamma$ factoring the total coefficients, evaluate the factorization on the parameter and entry variables. Thus $\gamma(t)=c$ and $\gamma(L_\ell)$ is the corresponding entry of $u$. As $cd=1$, the parameter gets a unit value. Independently let $\theta$ be a character on the chart preserving the complex constants with $\theta(t)=c_0$ and $\theta(L_\ell)=\ell(x)$. As $\pi$ is a complex algebra map, $\theta\pi$ preserves the complex constants. On the two kinds of generators it sends the parameter to $c_0$ and the matrix entries to $\ell(x)$, hence it is evaluation at $(x,c_0)$. In particular take $\theta$ to be a character of the localized chart restricted to the polynomial chart and then embedded in an extension field. The two calculations use the same presentation and do not impose a relation between the kernel of $\gamma$ and the kernel of $\theta$.

**Construction of the ambient action of the Laurent matrix.** Suppose every form vanishing on $U$ reads zero on the total matrix with coefficients in $S$. The preceding linearity and annihilator criterion give a linear map into the actual scalar ring killing the annihilator of $U$. Use this map and the parameter coefficient in the chart factorization. This gives a complex algebra map $\gamma$ whose composite with the presentation is the prescribed total action on $P$. For any two such maps the composites agree on all polynomials. Every element of the chart lifts to $P$ by surjectivity, so the maps agree. This proves existence and uniqueness without choosing a graph or imposing a character on the effective algebra. Apply the result to the Laurent Witt matrix for a middle slice module. The just proved Cartan calculation gives the vanishing for every $U\supseteq\mathfrak p$. This applies to $\mathfrak p$ itself and to $\mathfrak g$, since the defining conditions of $\mathfrak p$ include membership in $\mathfrak g$.

**Rank at a point of the ambient chart.** Let $N$ be a module over the effective total algebra $D$ with parameters $c,d$, $cd=1$, and let $\gamma$ be the action of the ambient chart $A$ just constructed. Put $t=L_b(\operatorname{pr}_2)$ and $C=A[t^{-1}]$. Since $\gamma(t)$ is a unit the universal property gives a unique homomorphism $\delta:C\to D$ extending $\gamma$. Give $N$ the resulting $C$-action. Let $\psi:C\to F$ be an arbitrary graph homomorphism. Assume its composite into a field extension $\Omega$ has the complex, parameter and entry values of $(x,c_0)$. The preceding character calculation gives equality on $P$ with evaluation at this point. The presentation $P\to A$ is onto. Its composite with $\gamma$ is precisely evaluation at the total coefficients. Use these two equalities of maps and the comparison for the ambient polynomial chart to obtain
$$
 \dim_F(F\otimes_{C,\psi}N)=
 \dim_\Omega(\Omega\otimes_{P,(x,c_0)}N).
$$
No character on $D$ is used.

**Scope on the ambient chart.** [The presentation is surjective](../../../CombUnipotent/LeviExtension/MatrixChartSurjective.lean). The [Witt entry](../../../CombUnipotent/LeviExtension/LaurentCartanEntry.lean) and [action](../../../CombUnipotent/LeviExtension/LaurentCartanFactor.lean) results apply to a middle module satisfying the slice condition. The [rank comparison](../../../CombUnipotent/LeviExtension/AmbientChartComparison.lean) applies to an arbitrary module over the total coefficient algebra, given the factorization of its coefficients through the chart, the unit condition and the stated values of the character. These results do not yet construct the translated middle representative of an actual transverse graph.

**The localized action on the actual Laurent coefficients.** Fix an ambient chart on a vector space $U$ containing $\mathfrak p$. Choose its unique homomorphism $\gamma$ just constructed for the Laurent symbol. This is a definition using the existence theorem. The resulting action is independent of all retractions since any map with the same composite equals $\gamma$ by chart surjectivity. On a restricted matrix form the value of $\gamma$ is the corresponding entry. It sends the chart parameter $t$ to $T$, which is invertible with inverse $T^{-1}$ by multiplication of Laurent monomials. For any localization $C=A[t^{-1}]$ put $\delta=\operatorname{lift}(\gamma)$. Its restriction to $A$ is $\gamma$ by the universal property. The same property proves uniqueness of $\delta$ among ring maps restricting to $\gamma$. Thus each module over the Laurent coefficient algebra has compatible $A$ and $C$ actions by restriction, with no reliance on a graph being present. Apply the ambient rank comparison to each such module with the map $\gamma$ and the just proved unit identity.

**A single module for all branches.** Fix the representation of the compact Levi subgroup on the middle slice module. Define $D(h)=\rho(h^{-1})$, and write $F$ for the regular covariants in $N$ and $M$ for the covariants in its Laurent extension. The condition on the action of the linear matrix generators is exactly the one needed for stability of $F$ under the unit coefficients. The coefficient isomorphism identifies $M$ with the finitely supported Laurent sums in $F$, with the indicated formula on a single coefficient. Multiplication by the two Laurent powers shifts indices and preserves finite support. A Laurent matrix entry is the sum of the degree-one grading term and a degree-zero middle term, so the previously established stability under all entries applies. Thus the full scalar algebra preserves $M$, independently of a graph, a character or a choice of nilpotent representative. In particular one obtains a fixed module for the empty graph family too.

**The ambient Laurent summand.** Fix $U\supseteq\mathfrak p$, a linear chart $b$ on $U\times\mathbf C$ and the module $M$ of Laurent covariants. Give $M$ the localized chart action by restriction of its Laurent coefficient action. Let $\psi:C\to F$ be a graph character. Suppose that after extending the field to $\Omega$ the complex constants retain their values, the chart parameter has value $c\ne0$ and every matrix form reads the corresponding entry of
$$
 x=\operatorname{Ad}_{\chi}\bigl(ca+j(\operatorname{Ad}_{\xi}(1\otimes e))\bigr),
$$
where $e$ is a nilpotent middle point over $\mathbf C$, $\xi$ a Levi character and $\chi$ a compact cover character, with the stated compatibility for the Levi representation. The ambient chart comparison changes $\dim_F(F\otimes_{C,\psi}M)$ to the dimension of the polynomial tensor fibre at $(x,c)$. The translated tensor calculation identifies this dimension with $\dim_{\mathbf C}(N/\mathfrak m_eN)$. The polynomial action on $M$ is the same in both comparisons since the chart action was proved to extend precisely the assignment of total coefficients. The scalar stability used to define $M$ is a property, so its proof in the translated calculation gives the same module structure as the point-independent proof. No assumption that $\psi$ factors through the image on this layer occurs. In particular a zero point fibre contributes zero.

**An intrinsic matrix on each branch.** Let $b:U\times\mathbf C\to\mathbf C^\tau$ be the chosen chart and let $\theta:A\to\Omega$ be a character on its polynomial ring preserving complex constants. Write $b^{-1}e_j=(u_j,t_j)$. Define
$$
 X_\theta=\sum_j\theta(Z_j)\otimes u_j\ \in\ \Omega\otimes_{\mathbf C}X .
$$
For a linear function $L$ on the chart space, evaluating its polynomial gives $\sum_j L(b^{-1}e_j)\,\theta(Z_j)$, with the complex scalars mapped to $\Omega$. For the parameter this is $\sum_j t_j\theta(Z_j)$. For a form $\ell$ on $X$ this is $\sum_j\ell(u_j)\theta(Z_j)=\ell(X_\theta)$ by evaluating on the pure tensors and summing. Thus the point is intrinsically determined by these values since linear forms separate tensors after scalar extension, by expansion in a complex basis of $X$. In particular every form vanishing on $U$ reads zero, and the matrix is the image of the same sum with the vectors in $U$. Equality of characters on the restricted entries determines equality of the associated matrices. The calculation applies directly on a transverse graph even when no signed representative has yet been identified.

**Evaluation before localization.** In the Cartan graph calculation let $R=\mathbf C[[w,s]]$, $F_s=\operatorname{Frac}(\mathbf C[[s]])$, let $v:B\to R^J$ be the joint graph map, $g:R\to B$ a common section and $I\subseteq\ker v$ the Cartan ideal. The quotient $B/I$ is an algebra over $A$. For $i\in J$ define
$$
 \theta_i:A\longrightarrow B/I\xrightarrow{\bar v}R^J
     \xrightarrow{\operatorname{pr}_i}R\xrightarrow{\tau}F_s ,
$$
where $\tau$ sets the orbit coordinates to zero and embeds the remaining series in $F_s$. If $a$ has image $\bar b$ in $B/I$, the value is $\tau(v(b)_i)$ by the quotient lift identity. For $b=g(r)$ this equals $\tau(r)$. Thus, when complex constants and the parameter agree with the corresponding common-section values in the quotient, this map preserves constants and takes the parameter to the nonzero transverse uniformizer. Extend to any compatible field $\Omega/F_s$; constants are still complex constants by the tower identity and the uniformizer is still nonzero by injectivity. Every graph character on $C$ in the Cartan graph calculation restricts to exactly $\theta_i$ by its defining identity. In particular this determines the entire matrix over $\Omega$ independently of the choice of a lift to $C$.

**Matrix coordinates in the formal splitting.** Take $A$ to be the ambient chart ring, with $t$ its last-coordinate polynomial. Let $X_i=X_{j\theta_i}$ for the field inclusion $j:F_s\hookrightarrow\Omega$. This is an element of $\Omega\otimes X$ specified by the completed branch, independently of the module and the graph character after localization. The common-section identities for constants and $t$ give the extended character values on those polynomials. By the preceding linear calculation it also takes the value $\ell(X_i)$ on every matrix form. If $\psi_i$ is the character obtained from the localized Cartan graph, its restriction is $\theta_i$. Composition with $j$ gives the three required identities on the localized generators. The parameter value is $j(\tau(s))\ne0$. In particular the geometric condition for a given translated matrix $x$ is exactly $X_i=x$: one implication follows by evaluation on all forms and the other by separation of tensors by linear forms. This reformulates the geometric task on the actual graph, without asserting that a given graph is translated or that its middle representative has the required real sign.

**Rank of a branch supplied by the Cartan quotient.** Work with the actual $M$ and $C$ of the ambient Laurent calculation. Let $X_i$ be the matrix recovered from the transverse coordinate values in the preceding paragraph. Assume for this branch the geometric identity
$$
 X_i=\operatorname{Ad}_{\chi_i}\bigl(j(\tau(s))\,a+
                 \iota(\operatorname{Ad}_{\xi_i}(1\otimes e_i))\bigr),
$$
where $j:F_s\hookrightarrow\Omega$ is the field inclusion, $\iota$ the middle lift, $e_i$ a nilpotent complex middle point and $\chi_i,\xi_i$ compatible geometric characters. Use the restriction identity for the supplied character $\psi_i$, the common section on the complex constants and its compatibility with the time coordinate. The three hypotheses of the ambient Laurent calculation then follow: the extended map preserves constants, the time coordinate goes to $j(\tau(s))\ne0$ and each entry has the value at the displayed translated matrix. Thus the branch rank over $F_s$ is precisely the dimension of the complex fibre at $e_i$. These implications use the geometric equality only. They do not prove that the equality holds for each corrected signed branch.

**The sum over a finite family of graphs.** Use the same middle module, compact Levi action, Laurent matrix and ambient chart on every component. Suppose that the joint evaluation on a finite index set $J$ gives the restriction equations for characters $\psi_i$ on the localized chart. Suppose for each $i$ the reconstructed matrix equals the translation specified above with data $\chi_i,\xi_i,e_i$. The Laurent action and hence the restricted chart module are independent of $i$, even if $J$ is empty. The preceding calculation applies to every $i$ and gives
$$
 \sum_{i\in J}\dim_{F_s}(F_s\otimes_{C,\psi_i}M)
   =\sum_{i\in J}\dim_{\mathbf C}(N/\mathfrak m_{e_i}N).
$$
The index set consists of components. If two components yield the same complex fibre they are both counted. A zero fibre contributes zero and for an empty indexing set the two sums are empty.

**From the completed central module to all middle fibres.** Let $P$ be a finite module over the finite ambient chart $A$, and suppose $P\to M$ exhibits its localization at $t$ as the actual Laurent covariant module with the restricted action. Use the common-section, power bounds, finite quotient and regularity hypotheses of the Cartan graph length calculation. Write $B_0=B/I$, $z=g(s)$ and $Q=(B_0\otimes_A P)/z(B_0\otimes_A P)$. Suppose an ideal $K$ in $B_0$ has $K^nQ=0$ and the successive quotients $K^j Q/K^{j+1}Q$ are free over the orbit series ring with bases of sizes $d_j$. Under the geometric identification just given on each graph,
$$
 \sum_{j<n}d_j=\sum_{i\in J}\dim_{\mathbf C}(N/\mathfrak m_{e_i}N).
$$
Indeed the chart action and its localization give the scalar tower on the punctured module. Apply the Cartan graph length calculation with exactly the given localization and quotient data. It produces characters satisfying the graph restriction equations as well as equality of the sum on the left with the sum of field ranks. Apply the preceding componentwise calculation to those characters and compose the equalities. This establishes the length comparison from the stated lattice and graph data, with no assumption on the graph ranks. The geometric input and the identification of the left side with the actual local multiplicity must still be constructed for the application.

**Current formal range.** The [localized action](../../../CombUnipotent/LeviExtension/LaurentCartanAlgebra.lean) and [stability](../../../CombUnipotent/LeviExtension/AmbientLaurentAction.lean) do not use a chosen graph. [Ambient graph evaluation](../../../CombUnipotent/LeviExtension/AmbientLaurentGraph.lean) uses the geometrically translated coordinate values. The [chart tensor](../../../CombUnipotent/LeviExtension/ChartSeriesPoint.lean) and [entry test](../../../CombUnipotent/LeviExtension/ChartSeriesEquality.lean) lead to [one rank](../../../CombUnipotent/LeviExtension/CartanLayerRank.lean), [all ranks](../../../CombUnipotent/LeviExtension/CartanLayerSum.lean) and the [central sum](../../../CombUnipotent/LeviExtension/CartanLayerLength.lean). The last equality still requires the chart data, finite lattice and its actual localization, regularity, orbit bases and the geometric identities on the graphs. It does not construct the corrected paths or compare the central sum with the localized length of the induced module. These distinctions apply in both central sectors of a cover.

**Recognizing the factors by their characters.** Keep the common section $g:R\to B$ of the finite family $v:B\to R^J$, with $z$ the image of time and $I$ the difference ideal. Let a field character kill $I$, keep $z$ nonzero and restrict to $\tau$ along $g$. Multiplication by $z^{2m}$ carries $\ker v$ into $I$, so the character kills $\ker v$. If no component kernel were killed, multiplying one element of each component kernel with nonzero character value would contradict this. The chosen component is surjective by the section. Subtracting the section applied to the value on that component puts the difference into its kernel. The character is therefore $\tau$ applied to that component. To distinguish the indices, use a lift of the $i$-th idempotent times the $m$-th power of time, supplied by the power bound. Its character value is nonzero on $i$ and zero elsewhere. When $J$ is empty the kernel is the whole ring and no such character exists.

**Recovering an indexing by paths.** Suppose that a family of maps to $\mathbb C[[s]]$ kills $I$, sends time to $s$ and sets every positive orbit coordinate to zero. On $R$ the induced maps to this series ring agree with the transverse substitution. Indeed both send the variables to the specified elements of the maximal ideal, and agreement on the variables implies agreement on the series by adic separation. Extend the values to the fraction field. Distinct maps remain distinct. The factor calculation gives an injection from the path set to $J$, hence a bijection when the finite cardinalities agree. If the paths read tensors $Y_i$ on the matrix entries, the corresponding graph tensors equal them by separation by linear forms. This proves [the path comparison](../../../CombUnipotent/LeviExtension/PathGraphMatrix.lean) and [the conditional length formula](../../../CombUnipotent/LeviExtension/PathSeriesLength.lean). Every index contributes, even if two middle fibres are isomorphic.

**The affine centre and formal extension.** In the completion at $(T,0)$ the matrix variables refer to differences from $T$. On a finite linear chart $b$ translation by $u$ replaces $Z_i$ by $Z_i+(bu)_i$. On generators these substitutions compose by addition, with inverse the shift by $-u$. A linear polynomial gains exactly its value at $u$. Precompose the centred polynomial map with translation by $(T,0)$ to obtain the absolute action on the lattice. Time is unchanged and the matrix entry for $\ell$ gains $\ell(T)$.

For a map $f:A\to D$ carrying an ideal $U$ into $J$ and killing the relations $L$, descend to $A/L$. The image ideal $U_0$ maps into $J$, so the induced maps on the power quotients are compatible. If $D$ is complete and separated at $J$, compose the limit map with the inverse completion isomorphism of $D$. The result agrees with $f$ on ordinary classes, in particular on scalars. If $U_0$ is finitely generated, any two extensions have equal values modulo $J^n$ for each $n$, since every completed class agrees with an ordinary class modulo the extended $U_0^n$. Separation proves [uniqueness](../../../CombUnipotent/LeviExtension/CompletedPathClass.lean).

**The positive comparison with its original coordinates.** At the signed point choose an equivariant retraction to the orbit directions and split them into the positive and negative eigenspaces. Keep the linear model for this retraction and the time coordinate. The local branch construction in these coordinates gives a graph family. The completed Cartan action fixes time, preserves the positive coordinates and negates the negative ones. Restrict the common section to series in time and the positive coordinates. Evaluation at a fixed prime followed by deletion of negative variables is a left inverse. Equivariance and finiteness of the original section give finiteness of this new section on the difference quotient. Use the positive comparison to choose the factor labelling and the uniform power bound, and identify the difference ideal with the Cartan ideal. The [signed comparison](../../../CombUnipotent/LeviExtension/CartanSeriesBranches.lean) uses the actual fixed primes as the index set. The number is one in the ordinary case, and two or zero in the exceptional case according as the distinguished pair is $(1,1)$ or not. A product with no fixed factor is allowed.

**Passing through the centred chart.** Let a separating family of geometric matrices $Y_i$ be given. Suppose the polynomial paths have zero origin, kill the incidence and Cartan equations, read time as $s$, read the positive coordinates as zero and on each linear form read the entries of $Y_i-1\otimes T$. Restriction to the origin agrees on the polynomial generators, so the ideal of variables goes into $(s)$. The quotient origin ideal is finitely generated by Noetherianity. Extend through the quotient and completion as above, using completeness at $(s)$. The ordinary Cartan generators kill the path, so the whole Cartan ideal does. The lifts agree with the given paths on the section generators. Equality of two paths would force equality of all readings of their matrices, hence equality of the matrices. The [lift](../../../CombUnipotent/LeviExtension/CartanPathLift.lean) therefore preserves separation and gives the entries of $Y_i$ on the translated chart.

**Central length and its limits.** Take as $Y_i$ the geometric compact translates of the time multiple of the grading plus the lifted geometric Levi translates of the nilpotent middle points $e_i$. Suppose there are as many such paths as fixed factors. For a finite chart lattice localizing to the Laurent covariants of the specified nilpotently supported slice module $N$, extend scalars by the translated chart followed by the Cartan quotient. Use this same action for regularity of time, for annihilation of the central fibre by an orbit-ideal power, and for the bases of the successive layers. Under these assumptions [the central length comparison](../../../CombUnipotent/LeviExtension/CartanPathLength.lean) gives
$$
  \sum_{j<n}d_j=\sum_i\dim_{\mathbb C}(N/\mathfrak m_{e_i}N).
$$
Indeed, apply the preceding lift and path detection with these absolute entries. The quotient basis assumption now describes exactly the successive orbit powers of the extended module modulo time.

**The signed coefficient on a permitted term.** At a marked nilpotent with the point of a permitted term of $E$, the column equality follows from the marked diagram formula and the column identity of the term. The fixed flag count is therefore the same as the signed branch cardinality. By the term count this is the factor $\mu=\operatorname{multiplicity}(s,k,\operatorname{rows} E)$. For an integral cycle $m$ over the source shape and signature, the term coefficient of the diagram induction is $\mu\,m(E)$. If the source coefficient is the sum of the fibre dimensions of reduced layers $N_j$ at $x$, and the $i$-th representative has a fibre linearly identified with the fibre at $x$ on each layer, then
$$
  \mu\,m(E)=\sum_j\sum_i\dim_{\mathbb C}(N_j/\mathfrak m_{e_i}N_j).
$$
Transport each fibre by its equivalence and sum the constant dimension over the paths. Distribute the resulting factor over the layers and cast to the integers. The [transport calculation](../../../CombUnipotent/LeviExtension/SignedLayerTransport.lean) counts every path, also for repeated representatives, and permits empty families. A vanishing fibre contributes zero. The hypotheses concerning the paths, the central lattices, the orbit bases and the comparison with the actual source and target cycles must still be established in the application.

**The geometric pencil satisfies the image and Cartan relations.** Let $E$ be the fixed isotropic plane and $T$ the centre in the signed slice. For a middle element $y$ in the adapted slice of the required column shape, conjugate $y$ by the middle action of $h\in H$, lift it to the Witt space, add $a$ times the grading and conjugate by a cover point $g$. The conjugated positive plane is an incidence witness. Indeed the operator acts on it by $a$, and on its orthogonal quotient it is conjugate to $y$. The compact actions preserve the slice. This [incidence test](../../../CombUnipotent/LeviExtension/IncidencePathValue.lean) applies also at $a=0$.

Take a polynomial vanishing on the incidence in this slice. Lift it to the polynomial presentation by all ambient linear forms and time. At the absolute matrix $Y$, a centred entry reads $\ell(Y)-\ell(T)$ and the time variable reads $a$. At fixed ordinary $g,h$ the readings are affine in $a$. The polynomial vanishes for every complex $a$, hence after extension to any scalar $c$. Now hold $g$ fixed. Each reading as a function of $h$ is a linear reading of the regular middle operator plus a constant. Applying the middle algebra character to the relation preserves its value zero. The vector acted on by $g$ is now fixed. Repeat the [regular operator calculation](../../../CombUnipotent/LeviExtension/AmbientPathEval.lean) for the cover character. These arguments use regularity over the original complex points only.

A chart character with those time and matrix values therefore kills the original polynomial, by [equality on the presented generators](../../../CombUnipotent/LeviExtension/PencilPathEquation.lean). Image equations vanish on the full incidence image and Cartan differences vanish on the slice. For a series path we may test both families after embedding into an extension of its fraction field, then [descend each zero](../../../CombUnipotent/LeviExtension/PencilPathEquations.lean) by injectivity. Thus [the central length theorem](../../../CombUnipotent/LeviExtension/PencilPathLength.lean) requires no separate path-ideal hypotheses. It still needs centred chart paths with the required time, orbit coordinates and distinct geometric matrix readings, the count of split factors, the common section and kernel bounds, and the regularity, localization and basis comparisons for the layer. Its sum counts all the indices, including different indices with the same middle representative.

**From a matrix displacement to a transverse path.** Put $A=\mathbb C[[s,u_i]]$ for a finite family of orbit coordinates. Suppose the joint displacement $D$ is a Lie algebra tensor over $A$ reducing to zero. Project it linearly to the signed tangent space and let $W_i(D)$ denote its readings in the chosen chart. Assume that their differentials at the origin are $du_i+c_i\,ds$. The constant terms vanish by compatibility of readings and reduction. Fix $s$ and substitute $W_i(D)$ for $u_i$. If two tangent points agree after substitution, they agree on $s$. Subtract the common time contribution to see that they agree on every $u_i$. The tangent comparison and the [complete local inverse theorem](../../../CombUnipotent/Orbit/Eigenflag/SeriesCoordinates.lean) give an automorphism. Precompose the time axis with its inverse. The resulting map $r:A\to\mathbb C[[s]]$ sends time to time and kills the projected entries. By [compatibility of base change](../../../CombUnipotent/LeviExtension/SeriesPathCorrection.lean) the tensor $r_*D$ reduces to zero and has zero projected readings. This argument includes the empty list of orbit variables.

For any such corrected tensor $D_i$ over the time series ring, pair the displacement with time. Reading this pair is linear on the dual, and chart evaluation gives the unique character with those linear values. Its reduction kills every variable. When the linear projection kills the time direction, the character kills the orbit polynomials of the model by the [linear reading calculation](../../../CombUnipotent/LeviExtension/FormalPointConditions.lean). Its matrix readings after extension to the geometric field are obtained simply by extending the included displacement. The inclusion has a linear retraction over $\mathbb C$, and an injective change of coefficients is injective on these tensors by testing all dual readings. Adding back the common centre preserves this separation. Consequently distinct $D_i$ restoring the indicated geometric pencils yield [the full indexed length sum](../../../CombUnipotent/LeviExtension/CorrectedPathLength.lean) with the remaining section, lattice and symbol hypotheses of the preceding calculation. In particular the proof needs no auxiliary path characters or assumption that their kernels are distinct.

**The compact correction in the positive chart.** Work at $T\in\mathfrak p$. Write $U=[\mathfrak g,T]\cap\mathfrak p$ and use the orbit retraction and split chart of the common section. The signed tangent consists exactly of the fixed vectors of the orbit involution. In the split chart their negative coordinates vanish, and conversely this vanishing makes a vector fixed. The positive entries restrict to an isomorphism $w:U\to\mathbf C^\alpha$ with inverse given by inserting zeros and applying the inverse full chart. Following the orbit retraction by this positive projection and $w^{-1}$ gives $p$. It fixes $U$, kills pure time, and its [polynomial readings](../../../CombUnipotent/LeviExtension/OrbitChartSection.lean) are precisely the positive entries used by the common section. Adjoin time as the extra coordinate of the chart $e$ on $U\times\mathbf C$.

The bracket with $T$ maps $\mathfrak k$ onto $U$. Indeed, for an orbit vector in $\mathfrak p$, choose any preimage in $\mathfrak g$ and take its compact component. The other component brackets into $\mathfrak k$, and it contributes zero since the bracket was signed. Choose a [linear lift](../../../CombUnipotent/LeviExtension/OrbitChartParameter.lean) $d$ and extend by zero in the time coordinate. This includes $U=0$.

For a [signed pencil](../../../CombUnipotent/LeviExtension/SignedPencilPath.lean) $N(y)=T+tA+t^2H(y)$, with $A$ signed and $H$ regular and signed near the origin, conjugate by the scaled Cayley motion of $d(y)$. Its value is the identity at zero. On a principal open the motion is invertible, preserves the form and commutes with the grading. Thus the centred conjugate is in the Lie algebra there. Use a linear retraction $j$ from ambient matrices to the Lie algebra to form its regular tensor expansion. The retraction fixes the actual centred operator on this open. The [first variation](../../../CombUnipotent/LeviExtension/CayleyPathCorrection.lean) of the projected family on $(v,\tau)$ is
$$
 p\big(j([d(v,\tau),T]+\tau A),0\big)=v+\tau p(jA,0).
$$
Together with time this is triangular with identity diagonal. Apply the formal inverse at $(0,t)$ to get a [time-preserving substitution](../../../CombUnipotent/LeviExtension/CayleyPathSection.lean) and a tensor $D$ with zero reduction and zero positive readings. The entries of its inclusion in the ambient space read the centred conjugate at this same substitution. After any coefficient change $u$, [adding $1\otimes T$](../../../CombUnipotent/LeviExtension/SignedPencilAbsolute.lean) restores the readings of the absolute conjugate. Each entry follows by applying $u$ to the rational equation and adding the constant reading. Uniqueness at a local point follows by clearing unit denominators and using separation by the dual.

This constructs the correction for a given preliminary family. The Lean application to [D3](signed.md#d3-deformations-inside-the-cartan-slice) still has to supply the actual families, their geometric orbit realizations and separation before applying the indexed length calculation.

**From a complex family to a prescribed geometric point.** The
[geometric fibre lemma](../../../CombUnipotent/LeviExtension/GeometricFibreLift.lean)
uses the prime kernel of the specified field point. The exceptional
closed set must miss that point. This matters when the parameter
satisfies relations. Take the finite polynomial algebra on the
parameters and the required values and specialize modulo the kernel.
For each rational reading, the denominator and the polynomial defining
its agreement neighborhood are nonzero at the local parameter point.
Their product with the time coordinate stays nonzero there. Every
complex specialization off the resulting closed set satisfies all
the prescribed readings with nonzero time. The hypothesis on complex
lifts then makes the image of the coefficient algebra dense on this
support. The geometric fibre lemma yields a common lift over the
algebraically closed field. See
[the rational graph theorem](../../../CombUnipotent/LeviExtension/RationalGraphLift.lean).

For a family of operators, choose a basis and use every coordinate.
Include time as one more coordinate of the graph, even if the operator
space is zero. A single character then takes the universal tensor and
the time element to their prescribed values. See
[the simultaneous lift](../../../CombUnipotent/LeviExtension/PencilSectionLift.lean).
The identification of a complex character with the original action uses
[regularity of the vector function](../../../CombUnipotent/LeviExtension/GeometricMotionAgreement.lean).
For a signed pencil $N=T+tA+t^2R$ with a regular remainder,
assume the punctured realization of D3 at the original complex points.
A [Cayley correction through the compact cover](../../../CombUnipotent/LeviExtension/CompactMotionOpen.lean)
keeps this property. Locally the motion preserves the form and commutes
with the sign involution. Lift it pointwise through the covering map
and multiply the original outer conjugating element on the left.
No choice of regular lifts through the cover enters this argument.
The formal section fixes time and kills the positive orbit readings.
[The resulting displacement](../../../CombUnipotent/LeviExtension/CompactPencilPath.lean)
has constant coefficient zero and, after translation by $T$, agrees
with the action of the two geometric characters on the scaled grading
element and the lifted middle element.
**Testing the corrected graphs and adding their ranks.** For a regular
pencil $T+tA_i+t^2R_i(t)$ use the same positive orbit coordinates and
time section on every branch. Take the time variable to a square-zero
element $e$. The remainder vanishes there. Conjugation by a matrix
$I+eZ_i$ with inverse $I-eZ_i$ leaves
$T+e(A_i+[Z_i,T])$. This [first derivative](../../../CombUnipotent/LeviExtension/CompactPencilDerivative.lean)
is a test on the corrected displacement since its base point is fixed.
If two displacements coincide then $A_i-A_j=[Z_j-Z_i,T]$.
Thus distinct classes modulo commutators give [distinct graphs](../../../CombUnipotent/LeviExtension/CompactPencilFamily.lean).
With the signed graph count of D2 this exhausts the fixed graphs,
including the empty family.

[The transverse rank sum](../../../CombUnipotent/LeviExtension/CartanPositiveLength.lean)
in ACPI230243 now follows from the length calculation above. For one
reduced module $N$, each graph contributes the dimension of the fibre
at its specified middle element. This requires the punctured conjugations
in the compact cover, the regular parameter on the completed module,
a nilpotent filtration of the reduction and free orbit layers with the
specified ranks. The construction of these data on the normalized
induction lattice and the comparison of the middle signed points with
the source orbit are still needed.

**The exceptional part needed by Theorem 2.1.** In a good doubling put
$k=\kappa(s,|\lambda|,n)$ and let $u$ be the first column after the first
descent. Use the good-descent partition, with $|\lambda|\ge 2$. Write
$c_1,c_2$ for its original first two heights. A naive quaternionic
descent has $k=c_1$ and $u=c_2$, while the nonquaternionic orthogonal
case has $k=c_1-1\ge c_2=u$ by strictness. In the remaining case
$u>k$ forces $c_1=c_2$ and $u=k+1$, in orthogonal target type.
This is ordinary. Hence a correction must have $u\le k$, the target
is orthogonal, and [the exceptional position is zero](../../../CombUnipotent/LeviExtension/PencilDoubleSeparation.lean).
The [first two target heights](../../../CombUnipotent/LeviExtension/PencilDoubleFormula.lean)
are then $(k+1,k-1)$. The two ordinary possibilities are $(k,k)$
and $(k+1,k)$. Thus there are $k-1$ long strings with a correction
and $k$ otherwise. The latter count includes the case of a single
untouched one-chain.

In the split case the two primitive signs give positive dimensions in
the two eigenspaces of $\ker T/(\ker T\cap\operatorname{im}T)$. Each
primitive form is symmetric and nondegenerate. A nonzero symmetric
form has a vector with nonzero square by polarization. Lift and scale
one vector of each sign, making their squares $1/2$ and $-1/2$. They are
orthogonal since the grading is an isometry. Their sum $u_0$ and
difference $v_0$ are [isotropic kernel vectors](../../../CombUnipotent/LeviExtension/PencilShortModel.lean)
exchanged by the grading, with $B(u_0,v_0)=1$. Set
$A x=B(v_0,x)u_0-B(u_0,x)v_0$. Then $A$ is skew, anticommutes with
the grading, and $TA=AT=0$. For every $Z$ we have
$B([Z,T]u_0,v_0)=0$, whereas $B((A-(-A))u_0,v_0)=2$.
This [separates the two orientations](../../../CombUnipotent/LeviExtension/PencilShortTangent.lean)
in the ambient tangent quotient. A pure pair has no split orientation.

**Long strings on the puncture.** The [signed velocity family](../../../CombUnipotent/LeviExtension/PencilDoubleDeformation.lean)
has the exact count above, including the empty family. This only
specifies the constant and first-order terms. On a string of length
$m+1\ge2$ let $T$ lower the index by one, killing slot zero. Reverse
the edge from $i+1$ to $i$ by $E_i$, which sends slot $i$ to $i+1$
and kills the others. Take $i=\lfloor m/2\rfloor$, $j=m-1-i$,
$W=(E_i+E_j)/2$, and $X=T+z^2 W$. In the alternating antidiagonal
form the adjoint of $E_i$ is $-E_j$. Both maps change the grading
sign, so $W$ is skew and odd.

Let $e$ place a vector in slot $m$. The difference of powers
$X^{m+1}-T^{m+1}$ is the sum of $X^{m-k}(X-T)T^k$ for $0\le k\le m$,
by cancellation of consecutive mixed products. On the last slot
$E_i$ contributes only for $k=m-i$. The vector in slot $i+1$
then equals $X^{m-i-1}e$ since $j\le i+1$. This contributes
$X^{m-1}e$ before the scalar factor, as does the reflected edge
since $i\le j+1$. Coincident edges contribute the same vector twice
with weight $1/2$. Every slot is generated from the last one under
$X$ by successively subtracting terms landing in higher slots. Thus
the [polynomial relation](../../../CombUnipotent/LeviExtension/PencilChainClosed.lean)
$X^{m+1}=z^2X^{m-1}$ holds everywhere.

Put $n=m-1$. At $z\ne0$ take the two outer columns and $n$ residual
columns
$$
 p_\pm=(X^{n+1}\pm zX^n)e,\qquad
 q_j=(X^{n+1-j}-z^2X^{n-1-j})e,\quad 0\le j<n.
$$
Addition and subtraction recover $X^{n+1}e$ and $X^ne$.
Each $q_j$ recovers the next lower power by division by $z^2$.
The higher powers reduce by the relation, so these columns span.
Their domains together have the dimension of the original string.
Multiplication by $X$ acts by $\pm z$ on $p_\pm$, kills $q_0$
when present and sends $q_{j+1}$ to $q_j$. The sign of $X^k e$
is $(-1)^{k+m}$ times the primitive grading, so the two roots are
exchanged via that grading and $q_j$ has sign $(-1)^j$ times it.
This proves the [graded splitting](../../../CombUnipotent/LeviExtension/PencilStringRealization.lean)
also for $n=0$. The next comparison supplies the compact conjugations once the
strings and their dimensions have been assembled. Identifying the
middle signed point and the lattice ranks is a further step.

**The same middle point for every parameter.** Suppose each $T(z)$,
$z\ne0$, is skew and odd, and that the action and the Cartan grading
in a frame $F_z$ on $(U\oplus U)\oplus W$ are
$$
 (a,b,w)\longmapsto(za,-zb,Nw),\qquad
 (a,b,w)\longmapsto(Db,Da,Rw).
$$
The maps $D,R,N$ are independent of $z$, $N$ is nilpotent and
$\dim U=\dim E$ for the fixed isotropic flag $E$.

First, any graded linear equivalence $L$ intertwining two such skew
operators can be [corrected to an isometry](../../../CombUnipotent/LeviExtension/PencilOrbitConjugate.lean).
Write $B(Lv,Lw)=B(Av,w)$ in the original form. Nondegeneracy makes
$A$ invertible and symmetry or skew symmetry makes it self-adjoint.
Moving the grading through both forms shows that $A$ commutes with
the grading. Moving the skew operators across shows that $A$ commutes
with the source operator. Choose a polynomial square root $P(A)$.
Indeed, on each primary factor at a nonzero eigenvalue $\lambda$,
choose a square root of $\lambda$ and lift it one order at a time.
At order $j$ the new coefficient changes the error by twice that
nonzero square root times the coefficient of $(t-\lambda)^j$.
Thus the error can be killed through the multiplicity in the
annihilating polynomial. Combine these residues by the coprime
factor identity. The resulting $P(A)$ is self-adjoint and commutes
with the two source maps, so $L P(A)^{-1}$ has all the required properties.

Take $N^n=0$ and set $J=T(1)^{2n+1}$. This odd power is skew and odd
and has blocks $(1,-1,0)$. Squaring the grading gives $D^2=R^2=1$.
Choose an isomorphism $g:U\to E$. Using $g,gD$ on the two roots
converts the twisted exchange to the usual exchange in Witt coordinates.
The full graded spaces agree, and the two outer terms agree as a graded
pair. Subtract their positive and negative dimensions to get equal
dimensions in each grade on the middle terms. Choosing isomorphisms on
the two grades therefore matches the middle gradings. The correction
above gives [a compact isometry](../../../CombUnipotent/LeviExtension/PencilOrbitMatrix.lean)
$l$ taking $J$ to the prescribed split grading.

Both products of $T(1)-J$ with $J$ vanish, so after conjugation by $l$
the difference kills both outer spaces and has image in the middle.
Its restriction $y$ is skew and odd and the map $w\mapsto l F_1(0,0,w)$
[intertwines both residual maps](../../../CombUnipotent/LeviExtension/PencilOrbitCoefficient.lean)
with the middle operators. In particular $y$ is nilpotent.
Now $F_z F_1^{-1}$ intertwines $zJ+T(1)-J$ with $T(z)$ and preserves
the grading. Correct it to a compact isometry $i_z$ as above.
Lift $i_z l^{-1}$ to the given compact cover by surjectivity. This
[realizes the family](../../../CombUnipotent/LeviExtension/PencilOrbitFormula.lean)
at a single $y$ for all $z\ne0$, without any regularity requirement on
the lifts. The argument uses the whole complex compact group and does
not select a central character.

**A uniform pencil on each row.** Write $M_i$ for the primitive space
of rows of length $i+1$. Choose a flag $\delta\in\{0,1\}$ indicating a
split of the length-one part. When $\delta=1$ and the index $0$ occurs,
require a symmetric primitive plane with grading signature $(1,1)$ and
orthogonal grading there. Let $d_i=\dim M_i$. The width of each root
and the remaining length are
$$
  (b_i,w_i)=
  \begin{cases}
   (d_i,i-1) & i>0,\\
   (0,1) & i=0,\ \delta=0,\\
   (1,0) & i=0,\ \delta=1 .
  \end{cases}
$$
In all three cases $2b_i+w_i d_i=(i+1)d_i$.
For $i>0$, use the previously constructed long string with zero linear
term. For an isomorphism $g:\mathbf C^{d_i}\to M_i$, use $g$ on one
root and $S_i g$ on the other, where $S_i$ is the primitive grading.
Since $S_i^2=1$, the grading now [exchanges the two sets of coordinates](../../../CombUnipotent/LeviExtension/PencilColumnRealization.lean).
On the remaining string it acts by $(-1)^j S_i$ in slot $j$ and the
operator is the shift. The shift vanishes after $w_i$ steps, also when
the remaining string is empty.

At $i=0$ the ordinary case keeps the whole primitive space with both
corrections zero. For the split case choose a normalized null pair
$u,v$ interchanged by the grading, with $B(u,v)=1$. The short plane
construction supplies this pair by applying the primitive quotient
calculation to the zero operator. Pairing with $v,u$ recovers both
coordinates, so these vectors form a basis. The operator $L$ with
eigenvalues $1,-1$ on $u,v$ is skew by the null pair equations and odd
by the exchange. Take zero quadratic term. In this basis $zL$ has the
two prescribed roots, and swapping the basis gives the same ordered
roots for $-zL$. Thus [the two decompositions](../../../CombUnipotent/LeviExtension/PencilColumnFormula.lean)
use one choice of coefficients for all $z\ne0$.

**Sum of the graded models.** In a frame preserving the grading and
the form, take the direct sum of each of the two corrections. The
skewness equations add and the oddness equation holds on every
coordinate. Regroup the first root spaces, the second root spaces and
the middle strings separately. This intertwines the two actions
coordinate by coordinate. There are finitely many strings, so any
common upper bound for their nilpotency indices kills the sum by that
power. For the empty sum the identity on the zero space is zero.
Once the first root dimension equals $\dim E$, the fixed parabolic
argument yields [a common middle element](../../../CombUnipotent/LeviExtension/PencilWittFormula.lean)
for the family. The theorem takes the row decompositions and dimension
equality as inputs. To apply it one must supply those dimensions at the
given operator and identify the signed middle point.

**Realization at a specified target.** Let $T$ be a nilpotent
element of the Cartan summand, with a fitted diagram and grading type
as in [the signed section theorem](../../../CombUnipotent/LeviExtension/PencilFibreTangent.lean).
Take an isotropic flag $E$ and choose $\delta=0$ or $1$.
Suppose $\dim E$ is the second column of $T$ plus $\delta$.
For $\delta=1$ suppose also that the ambient form is symmetric, the
grading preserves it and the signed pair at index zero is $(1,1)$.
Use a graded string frame for this very $T$. A positive split flag
forces a nonempty length-one part, so the frame gives its two-dimensional
primitive plane with the required form. On every other row take the
ordinary model above. In the ordinary case there need not be any rows.

Choose all [row corrections](../../../CombUnipotent/LeviExtension/PencilResidualDeformation.lean)
before varying $z$. Denote their transported sums by $L,Z$. The sum of
the positive-index widths counts the rows of length at least two. The
only other contribution is $\delta$. Thus each root has dimension
$\dim E$ and the graded sum construction applies to both
$T+zL+z^2Z$ and $T-zL+z^2Z$. For each orientation one nilpotent middle
element $y$ works for every $z\ne0$, with a conjugator in the given cover
that may depend on $z$. For $\delta=0$ one has $L=0$. Otherwise take
$x$ in the length-one row with $Lx\ne0$ and let $p$ be projection onto
this row in the same frame. Then $Tx=0$, $pT=0$, and
$p[W,T]x=0$ for every endomorphism $W$. But $p(2L)x\ne0$.
This [separates the two velocities](../../../CombUnipotent/LeviExtension/PencilResidualTangent.lean)
even modulo the full space of commutators.

For an eigenvalue $a$ write $d_a(X,n)$ for the dimension of the
graded primitive quotient of length $n+1$. A string contributes its
primitive $a$-space to the graded kernel intersected with the image
of the $n$-th power exactly when its length is greater than $n$.
Indeed, evaluation in slot zero and insertion there are inverse on the
kernel, and insertion in slot $n$ witnesses membership in the image.
Subtract consecutive dimensions. A surviving long string has lost
two slots without changing its initial grading. The length-one part
survives only in the ordinary case. Hence both orientations give
$$
 d_a(y,n)=d_a(T,n+2)+\mathbf 1_{n=0,\ \delta=0}\,d_a(T,0).
$$
This computes all signed primitive dimensions. Identification with a
particular inducing point still requires inversion of the signed row
change. Passing from the sections to a module multiplicity also needs
the local length and induction comparisons.

**A common middle representative at a permitted term.** Assume the
good doubling, the partition and size bounds, the prescribed isotropic
dimension and the ambient row type. Let $T$ in the Cartan summand
have the doubled columns and a fitted signed point. Suppose this point
is a term of a permitted diagram $Y$ with the prescribed first column.
Put $u=\operatorname{rows}(Y)$ and $k=\dim E$. In this range either
$u\le k$ or the group is orthogonal and $u=k+1$. The column formula
gives the width required above. In the split case the fitted point
has the exceptional pair in degree zero. Indeed the term formula gives
that pair at the exceptional position, and the good doubling makes
that position zero. In either order of the two heights, shifting the
output signed values by two and adding back the ordinary degree-zero
pair at index zero recovers the signed values of $Y$. In the split
case there is no addition. This is the inverse of removing the head
correction, which is bounded by the source head. Hence both punctured
middle operators fit $Y$ and have its columns, including any zero
padding. See [the middle calculation](../../../CombUnipotent/LeviExtension/PencilLimitOrbit.lean).

Fix any nilpotent middle representative $x$ in its Cartan summand
fitting $Y$. The signed classification gives an isometric intertwiner
preserving the grading from $x$ to each of the middle operators.
Extend it by the identity on the two outer summands of the Witt
decomposition. The extension intertwines the pencils since it commutes
with the flag grading and respects the middle inclusion and projection.
Lift the compact conjugacy through the full cover and compose at
each nonzero parameter. This leaves the sections, including their
velocities, unchanged. Thus their [common inducing representative](../../../CombUnipotent/LeviExtension/PencilLimitLift.lean)
can be taken to be $x$.

For a module $N$ with the stated Cartan slice, nilpotent support and
regular Levi covariance, use these sections in the positive length
calculation. For any finite lattice localizing to that covariant
module, assume parameter regularity after completion and a nilpotent
filtration of its special fibre by free layers over the orbit
coordinates. With layer ranks $d_i$ the result is
$$
\sum_i d_i = m \dim_{\mathbf C} \operatorname{Fibre}(N,x).
$$
Each label contributes this same fibre dimension. For $u\le k$ the
number $m$ is $1+((k-u)\bmod 2)$ in the orthogonal case and one
otherwise. In the remaining case $m=1$. This
[local theorem](../../../CombUnipotent/LeviExtension/PencilBranchFormula.lean)
uses no assumed branch count or cycle equality. Applying it to the
actual induced module still requires the lattice and filtration
comparisons.

**All signed target points.** Fix a good doubling with the partition,
size, parity, row type and flag dimension of
[the rank formula](../../../CombUnipotent/LeviExtension/PencilRankFormula.lean).
The input $N$ is a finite middle module on the Cartan slice with
nilpotent support and the specified regular Levi action. Give its
source orbit the coefficient $\dim_{\mathbf C}\operatorname{Fibre}(N,x)$
using the orbit representative $x$. Denote this cycle by $c_N$.

At a fitted target $D$ the
[signed alternative](../../../CombUnipotent/LeviExtension/PencilSliceOrbit.lean)
first recovers a reference diagram from the column data, even if $N$
has zero fibre there. If the exceptional plane cannot split, the
geometric label set is empty and the signed induction has no term at
$D$. Both values are zero. Otherwise the split test gives the necessary
initial pair. Restore the middle pairs from the later pairs of $D$,
adjusting terminal zero pairs to match the required column list.
The [inverse rule](../../../CombUnipotent/LeviExtension/PencilInducedFormula.lean)
recovers an admissible signed term giving $D$. Use its middle
representative in the local length computation above. The multiplicity
rule for signed induction gives the same product. Thus for every
localized lattice with the regular parameter and finite filtration by
free layers in that theorem,
$$
  \sum_i d_i=(\operatorname{inductionMap}_{\xi^\vee,k} c_N)(D).
$$
This argument uses no assumption that a supported middle point exists.
For the actual source layers, the orbit ideal annihilates each layer,
so its support lies on the Cartan slice and satisfies the rank bounds.
The bound at the end of the column list gives nilpotence. The
[weak cycle expansion](../../../CombUnipotent/LeviExtension/PencilSpecialRank.lean)
and linearity give the corresponding sum of induced coefficients.
The signature computation and realization of signed points give
[zero outside the ambient list](../../../CombUnipotent/LeviExtension/PencilSpecialClosed.lean).
Identifying the *target* side of this sum with the actual induced
module still requires the lattice, parameter, layer and specialization
comparisons.

**From the reduced middle layer to equations on the module.**
For a middle module $N$ killed by the orbit ideal, a scalar coordinate
on the middle factors through its effective quotient. Fix a compact
element and work first in the redundant presentation with time and
all ambient linear forms as generators. A variable for a linear form
has a lift to a polynomial over the middle coordinate ring. It is the
time variable times the translated grading entry plus the corresponding
linear middle entry. The time generator lifts to itself. These
[simultaneous lifts](../../../CombUnipotent/LeviExtension/PuncturedPolynomialLift.lean)
are closed under sums and products.

For each admissible middle point, the corresponding pencil satisfies
incidence at every scalar time. The plane has eigenvalue equal to time
and the residual ranks are the ranks of the middle operator. Transport
by the compact element preserves these properties. Subtract the chosen
centre. Every image equation and every difference with its Cartan
transform vanishes at the resulting points. Specialize the coefficients
of its lifted polynomial at a middle point. A complex polynomial
vanishing at all times is zero, so every coefficient belongs to the
middle orbit ideal. These coefficients act by zero on $N$, hence their
effective Laurent evaluations vanish. Surjectivity of the presentation
and cancellation of the two translations give the
[image kernel](../../../CombUnipotent/LeviExtension/PuncturedEquationShift.lean)
and [fixed equations](../../../CombUnipotent/LeviExtension/PuncturedEquationFixed.lean)
without supposing that a target algebra is reduced.

**Regularity across the three ring maps.** If an $A$-module $P$ is
killed by the kernel of a surjection $A\to R$, the tensor product
$R\otimes_A P$ identifies with $P$ as an $A$-module. Multiplication by
a regular scalar is an injection. A flat extension $R\to B$ preserves
the injection and tensor associativity identifies the result with
multiplication on $B\otimes_A P$. Finally, if $J\subset B$ annihilates
this tensor product, the further quotient by $J$ leaves it unchanged
as a $B$-module. This proves [regularity through the final
quotient](../../../CombUnipotent/LeviExtension/ParameterCompleteProjection.lean)
without requiring flatness of $B\to B/J$. For a proposed lattice the
[power clearing criterion](../../../CombUnipotent/LeviExtension/LatticeParameterModule.lean)
uses invertibility of time on its ambient module, a power clearing each
element and injectivity of the inclusion. The next comparison must use
these properties on the same polynomial submodule.

Apply the result separately to each $J'^i\operatorname{gr}X/J'^{i+1}\operatorname{gr}X$ with $J'=I(Y')$. The sum is the weak source coefficient by [B4](cycles.md#b4-the-associated-cycle-and-its-additivity). The equality of sums follows from exactness on the finite filtration and [S2](specialization.md#s2-specialization-in-one-parameter). An arbitrary point fibre need not be exact on that filtration. In particular the last argument does not replace the layer sum by the dimension of a single fibre of the unreduced module.
