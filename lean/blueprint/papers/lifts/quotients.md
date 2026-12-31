# The polynomial quotient and the two projections

[JAMS §§6, 8, 10](https://doi.org/10.1090/jams/1082) ·
[#49](https://github.com/jiajunma/unipotentrepn/issues/49) ·
[#693](https://github.com/jiajunma/unipotentrepn/issues/693) ·
[regular descent](../ac/regular.md) · [the actions](../ac/passage.md)

## W1. Both bounds on the same module

Take either member of a classical dual pair in [C1](../ac/compact.md).
Use the compact complexification $K$ with every component and sheet.
Let $M$ have finite length for the pair. In particular it is generated
over $U$ by a finite compact space, by [B2](../ac/cycles.md). We
explain the finiteness argument even if admissibility is yet to be
proved. Every simple factor is countable dimensional. An endomorphism
$T$ commuting with the pair is scalar. Otherwise every $T-a$ is
invertible by simplicity and for $v\ne0$ the vectors $(T-a)^{-1}v$
are linearly independent as $a$ ranges over $\mathbf C$. Indeed clear
the finitely many denominators. A nonzero polynomial in $T$ is
invertible by factorization, and evaluation of the numerator at each
pole detects its coefficient. This contradicts countable dimension.

Apply this to each symmetrized characteristic coefficient of the
defining matrix, using trace to identify the dual. It is central by
infinitesimal invariance of symmetrization and is fixed even by
reflections. The product of its scalar differences on the successive
simple factors kills $M$. Hence the full PBW zero set $X(M)$, and
also the support $S(M)$ of any good symbol, are nilpotent. Here a
coefficient identically zero is simply omitted. The zero set is
empty for $M=0$.

For later use any finite equivariant module on the slice supported
on the nilpotent cone has finite multiplicities. Filter by powers
of its reduced support ideal using [FA3](../ac/elementary-steps.md).
On a reduced layer choose any open orbit. It exists by finiteness
and local closedness of the signed orbits. The module there is a
bundle by the constant fibre dimension argument of B3. A map from a
fixed finite compact type is determined there by its evaluations at
one point. The kernel of evaluation on such maps takes values in
the submodule restricting to zero on that orbit, finite by
Noetherianity and supported on fewer orbits. Induct on the number
of orbits, reapplying the power filtration to this smaller support.
Averaging on finite spans gives exactness on compact types. Lifting
through the filtration of $M$, every finite collection of independent
copies lies in a sufficiently high level, so the finite bound for
the whole symbol also bounds the multiplicity in $M$.

Now apply [L1](../parabolic/linear.md) to $M$. The group $G^+$ in
that argument is contained in the action of the full isometry group
$G$ and contains its connected inner action. Consequently
$$
 S(M)\subseteq X(M)=\overline{G^+ S(M)},\qquad
 \overline{G X(M)}=\overline{G S(M)} .
$$
For a full orbit bound $\overline{\mathcal O}$ let $I$ be the
ideal of its intersection with the slice. The preceding equalities
give
$$
 X(M)\subseteq\overline{\mathcal O}
 \ \Longleftrightarrow\
 S(M)\subseteq V(I)
 \ \Longleftrightarrow\
 I^b\operatorname{gr}M=0\quad\text{for some }b\ge1 .
 \tag{W1}
$$
The last step takes powers of finitely many generators in the
annihilator and uses $1+\sum(b_i-1)$ for their common ideal.
One may pull this test back to redundant trace coordinates.
The relations of linear dependence already kill the symbol and
the trace pairing is perfect on the skew algebra and on its
Cartan summands by the two orthogonal involutions. This proves
8.2 without any regular descent hypothesis. At this bound the
top class vanishes just when $X(M)$ misses $\mathcal O$. Indeed
the boundary is closed and full invariant, and on the slice a
nonzero stalk has a nonzero reduced layer by Nakayama. Its
positive fibre dimension contributes by B4–B5.

## W2. The real oscillator and the specified character

Use $f:W\to V$, the form adjoint $f^*$ and the signs of
[T1](../ac/doubling.md). On the real space $fJ_W=J_Vf$ put
$$
 \Omega(f,g)=\eta_W\operatorname{tr}(f^*g),\qquad
 Df=-\eta_W L_V f L_W^{-1}.
$$
Conjugating the trace by $J$ gives reality. Opposite symmetries
give $(f^*)^*=-f$, so the form is alternating. The adjoint for
the two positive metrics $B(L-,J-)$ is
$f^\dagger=L_W f^* L_V^{-1}=-L_W^{-1}f^* L_V$ on this real
space, by moving $L$ across $B$. Thus $D^2=-1$,
$\Omega(f,Dg)=\operatorname{tr}(f^\dagger g)$ is real symmetric
positive definite and $D$ preserves $\Omega$. Complexification
recovers all maps because $f\mapsto J_V f J_W^{-1}$ is an
antilinear involution. The $i$-eigenspace of $D$ is precisely
$X$ of T1, equivalently $f=i\eta_W L_V f L_W^{-1}$. It is
the annihilation space. In coordinates $D(q,p)=(-p,q)$ its
letters have $p=-i q$. The opposite space $Y$ gives creation.
Such real coordinates exist by choosing a unit vector and its
$D$-mate and proceeding on the orthogonal complement.

Use the Schwartz path operators of [D1–D2](../counting/positive.md)
on this real symplectic space. The compact factors act preserving
$D$. A path in the full unitary centralizer of $D$ implements
any one such transformation. Its action on the vacuum is scalar
of absolute value one by the annihilation equations and unitarity.
Rescale to the character $\zeta$ of the lifted pair in
[T2](../ac/doubling.md), with the negative exponent on the target
as in A02. This prescription is independent of path and
multiplicative by covariance on products of creators and density.
It is continuous and smooth on Schwartz vectors, by choosing
local paths on the unitary group and computing the rescaling
scalar against the normalized vacuum. On the compact identity
component the local path derivative on the vacuum is
$-\operatorname{tr}_X(T)/2$ for $T f=B f-f A$, by normal
ordering in [V4](../ac/passage.md). It equals $d\zeta(T)$ by
the two traces in that calculation. This computes the derivative
of the quadratic itself, before identifying either group action.
The two actions therefore agree along compact paths by solving
the scalar differential equation on the vacuum.

For the real groups the positive polar contractions of C1
preserve the defining structures and lift to the covers.
In detail the adjoint of an isometry commuting with $J$ is
its inverse conjugated by $L$, so is again such an isometry.
Real powers of the positive square preserve the form by pairing
reciprocal eigenvalues, and commute with $J$. Thus all based
loops retract into the compact and each component has a compact
representative. The path formula of D2 now descends. Conjugation
by the specified compact operators preserves the local quadratic
action by covariance, so multiplying the actions on the compact
and on the identity component gives a representation on all
components. On a zero real joint space the same construction gives
only the prescribed character. This also proves that a change of
adapted real coordinates gives an isomorphic action. The unitary
implementer matches the vacuum lines and can be normalized on
them. All the comparisons above then agree on the compact factors
and on the local generators.

## W3. Algebraic finiteness

Let $R,R'$ be the two coordinate rings of the noncompact slices
of $W,V$ and $A=\mathbf C[X]$. The substitutions are $f^*f$
and $ff^*$. For a finite equivariant $R'$-module $N$ put
$$
 C(N)=(A\otimes_{R'}N\otimes\zeta)_{K_V}.
$$
This notation takes simultaneous differences. It agrees with
invariants by compact averaging on finite spans. A nonmatching
deck action gives zero and the matching twisted action descends.
Finiteness of $C(N)$ over $R$ follows as in
[AC04](../AC.md#ac04-why-the-image-filtration-is-good).
For the contraction used there, if $f^* f=0$ the graded image
is totally isotropic. Choose a homogeneous basis of it, lift
the dual basis with the required reciprocal gradings and
subtract half the mutual Gram matrix using the original basis.
This gives a graded hyperbolic summand. The map scaling the
image by $t$, the dual space by $t^{-1}$ and the perpendicular
by one is in the graded isometry group. Either lift gives the
same action on polynomials.

To spell out the finite generation, choose homogeneous positive
invariants generating the ideal of all such invariants in $A$.
Averaging each expression for a homogeneous invariant and
inducting on degree gives generation of the invariant algebra.
All positive homogeneous invariants vanish on $f^* f=0$ by
the contraction. A power of each generator belongs to the ideal
of the pulled back target coordinates, by the Nullstellensatz.
Averaging their coefficients puts those powers in the same
ideal in the invariant algebra. Its quotient there is finite
dimensional by the bounded monomials. Lifting a homogeneous basis
and inducting on degree proves module finiteness over $R$.
Finally the $A$-span of the invariant vectors upstairs is a
submodule of a finite $A$-module. Choose finitely many of those
vectors generating that span. For an invariant vector average
the coefficients to obtain generation over the invariant
algebra. This proof allows arbitrary nilpotent layers in $N$.

## W4. Goodness and the algebraic length

Use the polynomial image identified in V3–V5. Give a class of
$P\otimes v$, with $\deg P=j$ homogeneous and $v\in F_m M$,
weight $\lfloor j/2\rfloor+m$ for the image filtration on the
algebraic lift $A(M)$. For the source relation the raising term
of the oscillator is $-\operatorname{tr}(Bff^*)P$. Hence in the
next grade
$$
 [\operatorname{tr}(Bff^*)P,v]=[P,Bv] .
$$
Target symbols are multiplication by
$\operatorname{tr}(Af^*f)$ for a target letter $A$. Compact
differences are homogeneous for the polynomial degree and
preserve the source filtration. Sending a pure class to this
grade therefore gives
$$
 C(\operatorname{gr}_F M)\twoheadrightarrow\operatorname{gr} A(M).
 \tag{W4}
$$
Surjectivity follows from the definition of each image level.
Both parities use exactly the same formula. Each level is finite
dimensional and W3 and B2 prove goodness. A graded generating set
lifts to a finite generating set by induction on the level.

If $M$ has finite length, W1 makes the source symbol nilpotent.
The identity $(f^*f)^{j+1}=f^*(ff^*)^j f$ transports nilpotence
to the left side of (W4). More precisely, take a power killing
the source symbol of the ideal of the reduced source support.
Every pullback of a target nilpotence equation lies in the
radical of its extension to $A$, and a common power suffices by
the finite generator calculation in W1. It kills the tensor
and its quotient. The finite multiplicity argument in W1 now
applies to the right side. By PBW, $U$ is Noetherian by lifting
leading generators, and [CLF3](../ac/compact-length.md) gives
finite length. This proves 8.3–8.4 for the actual polynomial
lift, even when no descent has been fixed.

## W5. Bounds and projections

A full moment inclusion as in 8.5 need only be used on $X$.
For reduced source and target bound ideals $I',I$, it gives
$IA\subseteq\sqrt{I'A}$, so $I^bA\subseteq I'A$ for some
$b\ge1$. Thus if $(I')^c N=0$ then $I^{bc} C(N)=0$.
Apply W1, W4 and W1 again for the annihilator assertion.
In the presence of a given smooth source use
[V6](../ac/passage.md) on both actual quotients, whenever
the integral is defined by a continuous invariant pairing
annihilating the source differences. Every Lie word killing
the dense compact-finite subspace kills the whole smooth
space by continuity. Differentiation in a Hausdorff quotient
here can also be seen directly. The derivatives on the
Schwartz and given smooth factors are continuous. The product
rule extends to the completed projective tensor product since
on compact parameter sets the operators and every prescribed
finite list of derivatives are equicontinuous. The integral
Taylor formula on pure tensors passes by density, hence yields
the derivatives there. Closed invariant subspaces are stable
under these derivatives by taking difference quotients, and
the same Taylor formula passes to the quotient.

For the two compact-finite projections use image filtrations.
In each grade subtract a lift of the lower order term to
represent an element in a graded kernel by a vector in the
actual kernel. Intersection filtrations there are good by
graded Noetherianity. Apply [B4–B6](../ac/cycles.md).
The two losses are the classes of actual modules, independent
of filtrations. For regular descent there are also the two
losses of [J6](../ac/regular.md). In the order from prediction
to integral they come from taking the images of source layers,
passing to the algebraic symbol, projecting onto the full
smooth lift and projecting onto the integral lift. Their
sum is the difference between the prediction and the integral
cycle in the full stabilizer representation group. All four
statements include the zero module.

## W6. Evaluation on an arbitrary affine orbit

Here is also the full form of 8.14. Let $Z$ be a reduced affine
variety with a transitive action of a complex linear algebraic group
$K$, let $z\in Z$, and write $B=\mathbf C[Z]$. Let $N$ be a finite
equivariant module and $q:N\to E=N/\mathfrak m_zN$. Write
$p_g(b)=(gb)(z)$ and $V_g(y)=q(gy)$. We prove that evaluation
induces
$$
 N^K\simeq E^{K_z}.
$$
Local freeness follows by lifting bases near each point, since
fibre dimensions are constant and the base is reduced. Hence
$V_g(y)=0$ for all $g$ implies $y=0$.

Given $v\in E^{K_z}$, lift a basis of $E$ to $n_i$ in $N$.
On a principal open containing $z$ where these lifts generate,
the vectors $V_g(n_i)$ are a basis whenever $g^{-1}z$ belongs
to the open. The coordinates of $v$ in this basis are regular
functions upstairs by Cramer's rule. They are constant on each
fibre of $g\mapsto g^{-1}z$, since $hg^{-1}\in K_z$ for two
points in that fibre and this element carries the first basis
to the second and fixes $v$.

We justify descent on a nonempty open, which suffices. Shrink
to a nonempty principal open on a single irreducible component
avoiding all the others. Such an open exists by prime avoidance,
or by multiplying functions that vanish on the other components
and are nonzero on the chosen one. Denote its ring by $D$, the
ring upstairs by $C$, and the fraction field of $D$ by $F$.
Transitivity and reducedness give an injection $D\to C$.
For a coordinate $t\in C$ the difference $t\otimes1-1\otimes t$
in $C\otimes_D C$ is nilpotent by its vanishing on all closed
points. After passing to $F$ it vanishes. Indeed $C_F$ embeds
in a finite product of its component fields, by reducedness.
Their pairwise tensor products over $F$ are reduced. To see
this for $L\otimes_F H$, write $H$ as a finite separable
extension of a rational function field over $F$. Tensoring
the rational field with $L$ gives a localization of a polynomial
domain. The finite free extension embeds after passing to the
fraction field, where separability gives a product of fields
by factoring the separable minimal polynomial of a primitive
element. An element with distinct conjugates is obtained by
a linear combination of generators avoiding the finitely many
equalities of conjugates. Tensoring the component injections
over a field is injective, proving the assertion. Applying an
$F$-linear functional taking $1$ to $1$ on one factor now gives
$t\in F$ in $C_F$. Clear denominators and shrink once more to
obtain the regular ratios on the base, simultaneously for all
coordinates. In particular on some nonempty $D(c)\subset Z$
the coordinates are $p_g(u_i)/p_g(c)$ with $u_i,c\in B$,
absorbing powers of a common denominator into $c$.

Then $y=c\sum_i u_i n_i$ has $V_g(y)=p_g(c^2)v$ everywhere,
including over $c=0$. The elements $b$ admitting some $y$ with
$V_g(y)=p_g(b)v$ for every $g$ form an ideal stable by translation,
since $V_g(hy)=V_{gh}(y)$. Its nonzero element $c^2$ and its
translates have no common zero. The ideal therefore contains $1$.
The vector supplied for $1$ is invariant by uniqueness and has
value $v$ at $z$. This proves evaluation also for disconnected
groups. No averaging over a possibly nonreductive stabilizer
has been used.
